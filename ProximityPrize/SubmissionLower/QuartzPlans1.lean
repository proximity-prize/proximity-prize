import ProximityPrize.SubmissionLower.Sky081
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

def r133 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,13,42,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,13019678428⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1099720⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-462,0,10642156⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65633342⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r140 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,160,75,15,27,15136,2870,183484,2673,164907,34193,1795092,⟨907135,1158906,2098039,2216113,1787941,2111422⟩⟩
theorem sound140 : r140.Sound := confirm (p := r140)
theorem miss140 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨769383,0,-251771,-168189,-271432,390814,15495,-50530,49915154302⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1149518⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-432,0,6780032⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66076353⟩ v :=
  deriveRows (r140.omitted v hc h sound140 rfl)
def r138 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,160,75,15,24,15136,2870,183484,2673,164907,34193,1795092,⟨907135,1158906,2098039,2216113,1787941,2111422⟩⟩
theorem sound138 : r138.Sound := confirm (p := r138)
theorem miss138 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨769383,0,-251771,-168189,-271432,390814,15495,-50530,49917513619⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1149449⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-432,0,6053600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66076284⟩ v :=
  deriveRows (r138.omitted v hc h sound138 rfl)
def r107 : Round := ⟨⟨118,28,80,0,26,25,10,26,20⟩,false,154,75,20,22,14100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2258894,2242088,1788236,2380776⟩⟩
theorem sound107 : r107.Sound := confirm (p := r107)
theorem miss107 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-309208,434826,17298,-57708,55597525822⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-15,-1196910⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-630,0,6809334⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,15,65730532⟩ v :=
  deriveRows (r107.omitted v hc h sound107 rfl)
def r182 : Round := ⟨⟨117,28,80,0,21,24,14,21,23⟩,false,154,68,14,19,15720,3016,196533,2814,177072,33922,1566516,⟨907634,1183952,2089368,2205798,1930054,2479463⟩⟩
theorem sound182 : r182.Sound := confirm (p := r182)
theorem miss182 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨740180,0,-276318,-207718,-307587,430542,14664,-63476,55827473596⟩ v ∨
    Row.Holds ⟨68,0,0,24,-1,-1,-3,-10,-1065482⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-375,0,4715400⟩ v ∨
    Row.Holds ⟨-68,0,0,-24,1,0,3,10,65730175⟩ v :=
  deriveRows (r182.omitted v hc h sound182 rfl)
def r131 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,12,13,12874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55968690685⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1196403⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-325,0,2342704⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730025⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r162 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,154,75,16,18,14100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2277470,1858751,2515121⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-206814,-305859,434826,18756,-58737,55605233326⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1196684⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-493,0,4553654⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65730306⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r114 : Round := ⟨⟨118,28,80,0,27,25,11,27,20⟩,false,154,75,17,21,14100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2293568,2242088,1823400,2380776⟩⟩
theorem sound114 : r114.Sound := confirm (p := r114)
theorem miss114 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-309208,434826,16728,-58768,55599776686⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,2,-14,-1196844⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-558,0,5582808⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-2,14,65730466⟩ v :=
  deriveRows (r114.omitted v hc h sound114 rfl)
def r147 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,156,75,15,6,10520,3045,199955,2842,180264,34510,1800360,⟨918594,1198524,2251526,2305402,1881797,2546383⟩⟩
theorem sound147 : r147.Sound := confirm (p := r147)
theorem miss147 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨787890,0,-279930,-209618,-310001,440510,19366,-59535,56355073244⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1196358⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-464,0,1178016⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65729980⟩ v :=
  deriveRows (r147.omitted v hc h sound147 rfl)
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,145,102,28,52,30209,3045,199955,2842,180264,32277,2529633,⟨1023293,1118378,1977240,2118266,1871177,1480330⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762621,0,-95085,97530,-39881,118755,-20359,-11127,12137210317⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100520⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,46428159⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65634142⟩ v :=
  deriveRows (r44.omitted v hc h sound44 rfl)
def r188 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,28187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53248508879⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1065031⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1352880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65729724⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r77 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,153,102,14,7,15890,3045,199955,2842,180264,33901,2661705,⟨1075269,1176666,2077704,2228330,1969201,1559242⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796197,0,-101397,100970,-42833,126875,-18879,-12079,13175313382⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1098739⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-495,0,1906560⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65632361⟩ v :=
  deriveRows (r77.omitted v hc h sound77 rfl)
def r40 : Round := ⟨⟨118,28,80,0,22,26,16,22,14⟩,false,145,75,18,34,30209,3045,199955,2842,180264,32277,1678458,⟨858314,1118378,2007230,2151776,1891488,2057572⟩⟩
theorem sound40 : r40.Sound := confirm (p := r40)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨742317,0,-260064,-194196,-293120,409248,15438,-62482,52270282915⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-10,-1197034⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-494,0,20087655⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,10,65730656⟩ v :=
  deriveRows (r40.omitted v hc h sound40 rfl)
def r95 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,149,11,11,1000000,7002,3315,228440,3103,206886,34691,174844,⟨1165883,1378034,2129633,2191072,2129633,2394332⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨206757,0,-212151,-49836,-203260,285789,-7943,-7943,39716667078⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-322738⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-48,0,84000084000⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64069934⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,146,75,20,26,28419,3045,199955,2842,180264,32480,1689540,⟨863794,1125664,2020141,2165742,1938914,2071173⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨746460,0,-261870,-195598,-295191,412090,15681,-65492,52643534214⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1196910⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,16112439⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65730532⟩ v :=
  deriveRows (r41.omitted v hc h sound41 rfl)
def r30 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,148,65,8,19,43762,2730,167664,2538,150192,30954,1383501,⟨775005,1013145,1798013,1935576,1552003,1894388⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨628509,0,-238140,-179535,-268352,373086,13747,-49783,47927588708⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1039732⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,7876800⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66621922⟩ v :=
  deriveRows (r30.omitted v hc h sound30 rfl)
def r120 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,126,75,4,5,53252,3277,228375,3066,206808,29652,1467900,⟨883050,1136800,1915750,1922186,1828981,2145212⟩⟩
theorem sound120 : r120.Sound := confirm (p := r120)
theorem miss120 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨756000,0,-253750,-192346,-282330,383250,6436,-55055,51620584322⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-817510⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-120,0,1597500⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64302564⟩ v :=
  deriveRows (r120.omitted v hc h sound120 rfl)
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,143,10,60,200,16691,3345,232190,3132,210395,33591,149472,⟨1044365,1349097,2001031,2004175,2052458,3198017⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62438914756⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-334175⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,204623829⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63950300⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r27 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,153,65,17,17,9240,3135,206570,2929,186441,34447,1510022,⟨916075,1198187,2184181,2341013,1884071,2583650⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56718350004⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1196668⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-486,0,2993112⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65730290⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,132,75,78,63,42086,3277,228375,3066,206808,30918,1534392,⟨921330,1187260,2000092,2007668,1910857,2241986⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784458,0,-265930,-202048,-296154,401646,7576,-57779,54060921380⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-820150⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,212776704⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64305204⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
def r201 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,14812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,63035280139⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-329735⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,207340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63945860⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r24 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,160,24,13,18,33427,2592,155997,2405,139360,32325,427860,⟨784746,1026585,1868392,2016895,1482743,2091448⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨347940,0,-241839,-182185,-268503,382395,19203,-47698,48509294351⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1134485⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,8891050⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66978817⟩ v :=
  deriveRows (r24.omitted v hc h sound24 rfl)
def r68 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,15,28,16311,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨807540,0,-300150,-233094,-330560,449190,7395,-61554,61351331008⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-640152⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,7567376⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64125206⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,170,129,31,71,81286,1771,88550,1617,77231,27797,3411525,⟨597401,759500,1579156,1394712,1177094,1208891⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨174288,0,-162099,-107069,-175540,245476,10135,-32555,31987328575⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-728496⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,187278336⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68932106⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,129,36,88,53,104134,2275,129025,2100,114400,24675,525834,⟨692509,752713,1446566,1426897,1311703,1374168⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨362466,0,-60204,66066,3379,71400,-19669,-8181,7263205179⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-799836⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,500458392⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67430594⟩ v :=
  deriveRows (r11.omitted v hc h sound11 rfl)
def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,31667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,44014954474⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-311492⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,524847375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69301528⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r3 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,241,75,12,104,44550,1273,53181,1143,45192,32473,2008230,⟨705809,689005,1330657,1567441,1499745,978885⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨427245,0,16804,193173,133934,-50410,9473,2750,-12219900453⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-984087⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,60808020⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71153762⟩ v :=
  deriveRows (r3.omitted v hc h sound3 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
