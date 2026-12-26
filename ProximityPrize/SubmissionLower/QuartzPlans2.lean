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

def r132 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,153,102,14,17,15890,3045,199955,2842,180264,33901,2661705,⟨1075269,1176666,2112290,2228330,1969201,1559242⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796197,0,-101397,100970,-42833,126875,-19564,-12079,13164905775⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1099046⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-510,0,4289760⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65632668⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r193 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,13,9,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,13051624132⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1098772⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-476,0,2474920⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65632394⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
def r143 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,160,75,15,36,15136,2870,183484,2673,164907,34193,1795092,⟨907135,1158906,2098039,2216113,1787941,2111422⟩⟩
theorem sound143 : r143.Sound := confirm (p := r143)
theorem miss143 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨769383,0,-251771,-168189,-271432,390814,15495,-50530,49908076351⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1149725⟩ v ∨
    Row.Holds ⟨0,0,0,-74,0,0,-432,0,8959328⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66076560⟩ v :=
  deriveRows (r143.omitted v hc h sound143 rfl)
def r139 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,18,19,12874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound139 : r139.Sound := confirm (p := r139)
theorem miss139 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55959092815⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1196685⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-475,0,4891360⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730307⟩ v :=
  deriveRows (r139.omitted v hc h sound139 rfl)
def r110 : Round := ⟨⟨118,28,80,0,26,25,11,26,20⟩,false,153,75,17,19,15890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2245253,2228330,1812092,2365957⟩⟩
theorem sound110 : r110.Sound := confirm (p := r110)
theorem miss110 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-307132,431984,16978,-58376,55233565427⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-14,-1196754⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-540,0,5719680⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,14,65730376⟩ v :=
  deriveRows (r110.omitted v hc h sound110 rfl)
def r136 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,18,14,12874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound136 : r136.Sound := confirm (p := r136)
theorem miss136 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55962666490⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1196580⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-475,0,3668520⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730202⟩ v :=
  deriveRows (r136.omitted v hc h sound136 rfl)
def r194 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,152,75,13,32,17680,3045,199955,2842,180264,33698,1756032,⟨896674,1169380,2197694,2249538,1835705,2483859⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771318,0,-272706,-204010,-301717,429142,18146,-57939,54857477812⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1196956⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-406,0,8167236⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65730578⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r167 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,158,75,13,9,11906,2958,189776,2758,170772,34358,1822524,⟨910684,1166750,2147765,2267196,1732514,2130957⟩⟩
theorem sound167 : r167.Sound := confirm (p := r167)
theorem miss167 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨754326,0,-256066,-172780,-276057,398648,16357,-49404,50749454102⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1149074⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-392,0,1666560⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66075909⟩ v :=
  deriveRows (r167.omitted v hc h sound167 rfl)
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,28,51,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12993697270⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100491⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,26658424⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65634113⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,137,48,60,200,17167,3534,251441,3315,228440,33318,955272,⟨1075607,1364501,2048743,2177171,2095760,3307464⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨643992,0,-288894,-212946,-297343,417522,-4844,-51861,58407885253⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-360462⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,210460065⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63583374⟩ v :=
  deriveRows (r60.omitted v hc h sound60 rfl)
def r34 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,159,75,38,29,16873,2870,183484,2673,164907,33996,1784304,⟨901842,1152018,2085739,2202982,1777239,2098707⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨765396,0,-250176,-167068,-269681,388338,15255,-50201,49571325446⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1150162⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1053,0,19739070⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66076997⟩ v :=
  deriveRows (r34.omitted v hc h sound34 rfl)
def r50 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,127,75,30,146,62846,3066,206808,2862,186642,28770,1439088,⟨859530,1104474,1346016,2533168,1628464,3744846⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨718662,0,-244944,-249124,-204728,360612,7582,12834,50017303664⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-473708⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,286380108⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64483046⟩ v :=
  deriveRows (r50.omitted v hc h sound50 rfl)
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,91,80,4476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61154739412⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1047229⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33340248⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64663354⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,155,75,45,41,12310,3045,199955,2842,180264,34307,1789278,⟨913114,1191238,2238068,2291436,1870274,2530752⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783747,0,-278124,-208216,-307930,437668,19061,-59136,55928934152⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198013⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,23779056⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65731635⟩ v :=
  deriveRows (r43.omitted v hc h sound43 rfl)
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,117,127,11,12,58430,3472,243536,3255,221030,28644,2941776,⟨834476,1079816,1859643,2009666,1599566,2249639⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49615761928⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-996250⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,9114768⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64481304⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,126,75,36,267,58735,3161,213933,2954,193312,29036,1467900,⟨866404,1116654,1363404,2806298,1679337,2974924⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨709800,0,-250250,-295916,-168626,369250,49166,52629,51142262422⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-473156⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,582396428⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64482494⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r36 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,148,15,28,20,27972,2987,193140,2786,173908,32534,243384,⟨856964,1118330,2015101,2094288,1693890,2224722⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52639687032⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1113170⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,17033730⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65908934⟩ v :=
  deriveRows (r36.omitted v hc h sound36 rfl)
def r90 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,152,65,20,16,11057,3135,206570,2929,186441,34241,1500511,⟨910515,1190771,2170847,2326586,1872322,2567504⟩⟩
theorem sound90 : r90.Sound := confirm (p := r90)
theorem miss90 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨725154,0,-280256,-211308,-309400,442279,18775,-59351,56337024729⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1196726⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-567,0,3946635⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65730348⟩ v :=
  deriveRows (r90.omitted v hc h sound90 rfl)
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,145,75,15,24,56761,2639,164866,2450,147575,29855,1542900,⟨818325,1055925,1798081,1899309,1615789,2158829⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696225,0,-237600,-186574,-259520,352800,11663,-44885,48508150500⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-541249⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,22703600⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65730226⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,159,10,19,34,31781,2646,161910,2457,144846,32508,149847,⟨815226,1063760,1980647,1997992,1661223,2177659⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50092315346⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1040379⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,22245300⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66622569⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,140,68,36,14,78304,2405,139360,2225,123950,27425,1311440,⟨681140,886165,1638050,1650149,1304029,1469750⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨553460,0,-205025,-160634,-230976,309275,12099,-37830,41666400140⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-610598⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,43457610⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66979214⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,11,25,50530,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50095519586⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-541291⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,15764736⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65730268⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,133,29,23,48,80739,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1634505,1325128,1881513⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40460155850⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-873415⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,94946712⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66979889⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r94 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,10,1000000,7424,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨737739,0,-250272,-154679,-237501,344178,0,0,49199572393⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-93080⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,81642081642⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64626702⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r10 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,137,36,63,57,91809,2275,129025,2100,114400,26075,557658,⟨732133,796881,1472986,1430128,1388991,1455968⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨381042,0,-64748,70778,235,77000,-16783,-11013,7968529173⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-798966⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,340787584⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67429724⟩ v :=
  deriveRows (r10.omitted v hc h sound10 rfl)
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,55,114,60513,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11250094574⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-808182⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,389690840⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70977857⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
