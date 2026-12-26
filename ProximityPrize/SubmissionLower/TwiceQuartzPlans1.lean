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

def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,55,114,60513,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11272164734⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-808902⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,389690840⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70978577⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,129,36,88,53,104134,2275,129025,2100,114400,24675,525834,⟨692509,752713,1446566,1426897,1311703,1374168⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨362466,0,-60204,66066,3379,71400,-19669,-8181,7242330129⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-800682⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,500458392⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67431440⟩ v :=
  deriveRows (r11.omitted v hc h sound11 rfl)
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,140,68,36,14,78304,2405,139360,2225,123950,27425,1311440,⟨681140,886165,1638050,1650149,1304029,1469750⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨553460,0,-205025,-160634,-230976,309275,12099,-37830,41648381915⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-611255⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,43457610⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66979871⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,164,87,6,42,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1562742,1900582⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46554460009⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1099220⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,11611075⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67336765⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,159,10,19,34,31781,2646,161910,2457,144846,32508,149847,⟨815226,1063760,1980647,1997992,1661223,2177659⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50070372446⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1041054⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,22245300⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66623244⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,143,15,28,22,36832,2987,193140,2786,173908,31529,235224,⟨830104,1082580,2014128,2027508,1639290,2152742⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨237711,0,-252476,-188232,-282879,395612,13380,-53188,50794673111⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1113969⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,24565610⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65909733⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,155,75,45,41,12310,3045,199955,2842,180264,34307,1789278,⟨913114,1191238,2238068,2291436,1870274,2530752⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783747,0,-278124,-208216,-307930,437668,19061,-59136,55904233112⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198733⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,23779056⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732355⟩ v :=
  deriveRows (r43.omitted v hc h sound43 rfl)
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,28,49,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,12961549378⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1101445⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,25633100⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65635067⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,146,11,60,1000000,7609,3379,231911,3165,210140,34409,176916,⟨1160630,1375475,2126880,2126880,2126880,2393981⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨201583,0,-214845,-63225,-198283,286880,0,0,40261101122⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-193681⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,464027464027⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64071948⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,132,75,78,63,42086,3277,228375,3066,206808,30918,1534392,⟨921330,1187260,2000092,2007668,1910857,2241986⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784458,0,-265930,-202048,-296154,401646,7576,-57779,54036434324⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-820942⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,212776704⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64305996⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,137,48,60,200,17167,3534,251441,3315,228440,33318,955272,⟨1075607,1364501,2048743,2177171,2095760,3307464⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨643992,0,-288894,-212946,-297343,417522,-4844,-51861,58379398363⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-361317⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,210460065⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63584229⟩ v :=
  deriveRows (r60.omitted v hc h sound60 rfl)
def r86 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,13,28,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,13000908642⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100277⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-462,0,7177268⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65633899⟩ v :=
  deriveRows (r86.omitted v hc h sound86 rfl)
def r110 : Round := ⟨⟨118,28,80,0,26,25,11,26,20⟩,false,153,75,17,19,15890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2245253,2228330,1812092,2365957⟩⟩
theorem sound110 : r110.Sound := confirm (p := r110)
theorem miss110 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-307132,431984,16978,-58376,55209156707⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-14,-1197474⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-540,0,5719680⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,14,65731096⟩ v :=
  deriveRows (r110.omitted v hc h sound110 rfl)
def r133 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,13,42,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12987227254⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100683⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-462,0,10642156⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65634305⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r162 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,154,75,16,18,14100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2277470,1858751,2515121⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-206814,-305859,434826,18756,-58737,55580678446⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1197404⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-493,0,4553654⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65731026⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r193 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,13,9,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,13019172958⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1099735⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-476,0,2474920⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65633357⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
def r1000 : Round := ⟨⟨78,17,79,9,30,8,5,30,30⟩,false,262,62,27,82,21746,1269,54642,1139,46495,35199,1618641,⟨790698,795369,1668904,1218738,1418596,1560978⟩⟩
theorem sound1000 : r1000.Sound := confirm (p := r1000)
theorem miss1000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨563697,0,-4671,175014,115347,-19512,7421,11336,-7484150356⟩ v ∨
    Row.Holds ⟨62,0,0,17,13,-10,13,6,-853897⟩ v ∨
    Row.Holds ⟨0,0,0,-166,0,0,-952,0,50533056⟩ v ∨
    Row.Holds ⟨-62,0,0,-17,-13,9,-13,-6,70630359⟩ v :=
  deriveRows (r1000.omitted v hc h sound1000 rfl)
def r1008 : Round := ⟨⟨128,29,89,0,26,17,16,26,26⟩,false,138,102,18,30,21626,3435,243620,3219,221096,33027,2474397,⟨992272,1282301,2350488,2066130,2095930,2680565⟩⟩
theorem sound1008 : r1008.Sound := confirm (p := r1008)
theorem miss1008 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨894357,0,-290029,-222370,-317192,441003,12885,-62827,58971743339⟩ v ∨
    Row.Holds ⟨102,0,0,17,9,-1,9,-1,-903139⟩ v ∨
    Row.Holds ⟨0,0,0,-62,0,0,-570,0,12736536⟩ v ∨
    Row.Holds ⟨-102,0,0,-17,-9,0,-9,1,64126051⟩ v :=
  deriveRows (r1008.omitted v hc h sound1008 rfl)
def r1015 : Round := ⟨⟨103,25,95,8,26,18,9,26,26⟩,false,179,80,11,14,18296,2379,136656,2200,121450,34241,2058260,⟨976218,1073474,1892287,1882679,1865744,1897697⟩⟩
theorem sound1015 : r1015.Sound := confirm (p := r1015)
theorem miss1015 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681020,0,-97256,81061,-15018,117672,-9608,-17306,13311918637⟩ v ∨
    Row.Holds ⟨80,0,0,26,0,-9,0,-1,-749800⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-360,0,3292920⟩ v ∨
    Row.Holds ⟨-80,0,0,-26,0,8,0,1,67249487⟩ v :=
  deriveRows (r1015.omitted v hc h sound1015 rfl)
def r3002 : Round := ⟨⟨118,28,80,0,27,25,11,27,21⟩,false,151,93,19,28,19469,3045,199955,2842,180264,33495,2319609,⟨891194,1162094,2252093,2200814,1789476,2369262⟩⟩
theorem sound3002 : r3002.Sound := confirm (p := r3002)
theorem miss3002 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795426,0,-270900,-201345,-302428,426300,15711,-57592,54459733954⟩ v ∨
    Row.Holds ⟨93,0,0,25,-4,-1,2,-14,-1197807⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-620,0,11290860⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,4,0,-2,14,65731429⟩ v :=
  deriveRows (r3002.omitted v hc h sound3002 rfl)
def r3005 : Round := ⟨⟨120,29,105,8,27,27,8,27,35⟩,false,149,94,12,6,13338,3195,213740,2987,193140,33979,2382810,⟨1064718,1191090,2058702,2316383,1958670,2356465⟩⟩
theorem sound3005 : r3005.Sound := confirm (p := r3005)
theorem miss3005 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811216,0,-126372,63972,-40082,170244,-14151,-16056,18899911321⟩ v ∨
    Row.Holds ⟨94,0,0,35,0,-9,-8,-11,-1194209⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-403,0,1213576⟩ v ∨
    Row.Holds ⟨-94,0,0,-35,0,8,8,11,65465689⟩ v :=
  deriveRows (r3005.omitted v hc h sound3005 rfl)
def r3010 : Round := ⟨⟨117,29,79,0,24,27,8,24,26⟩,false,151,91,15,16,14476,3105,203030,2900,183135,33855,2310780,⟨886640,1160690,2159850,2280284,1692380,2548886⟩⟩
theorem sound3010 : r3010.Sound := confirm (p := r3010)
theorem miss3010 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨770025,0,-274050,-205509,-302457,435000,18869,-55341,54915110650⟩ v ∨
    Row.Holds ⟨91,0,0,27,-1,-1,-3,-19,-1244629⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-448,0,3936928⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,1,0,3,19,65909322⟩ v :=
  deriveRows (r3010.omitted v hc h sound3010 rfl)
def r3013 : Round := ⟨⟨117,29,79,0,25,27,8,25,27⟩,false,153,91,14,10,10860,3105,203030,2900,183135,34265,2339916,⟨897542,1175246,2220617,2308750,1713796,2614970⟩⟩
theorem sound3013 : r3013.Sound := confirm (p := r3013)
theorem miss3013 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨778199,0,-277704,-208349,-306220,440800,19603,-56081,55665443517⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-2,-19,-1244468⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-435,0,1791570⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,2,19,65909161⟩ v :=
  deriveRows (r3013.omitted v hc h sound3013 rfl)
def r3021 : Round := ⟨⟨117,29,79,0,23,27,8,23,27⟩,false,153,91,15,11,10860,3105,203030,2900,183135,34265,2339916,⟨897542,1175246,2152623,2308750,1713796,2614970⟩⟩
theorem sound3021 : r3021.Sound := confirm (p := r3021)
theorem miss3021 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨778199,0,-277704,-208349,-306220,440800,19067,-56081,55664415567⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-4,-19,-1244498⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-432,0,2084736⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,4,19,65909191⟩ v :=
  deriveRows (r3021.omitted v hc h sound3021 rfl)
def r3024 : Round := ⟨⟨117,29,79,0,22,27,9,22,10⟩,false,152,91,16,11,12668,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2106154,2294517,1737616,2030340⟩⟩
theorem sound3024 : r3024.Sound := confirm (p := r3024)
theorem miss3024 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-314843,437900,18063,-56179,55291435651⟩ v ∨
    Row.Holds ⟨91,0,0,27,-17,-1,-5,-18,-1244514⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-442,0,2583864⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,17,0,5,18,65909207⟩ v :=
  deriveRows (r3024.omitted v hc h sound3024 rfl)
def r3028 : Round := ⟨⟨116,27,81,1,28,26,11,28,27⟩,false,156,92,23,41,20453,2898,186732,2700,167931,33588,2297844,⟨885963,1131354,2218371,2199756,1779853,2457127⟩⟩
theorem sound3028 : r3028.Sound := confirm (p := r3028)
theorem miss3028 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792252,0,-245391,-161526,-257371,384912,14973,-50329,48342346907⟩ v ∨
    Row.Holds ⟨92,0,0,27,0,-2,1,-14,-1282099⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-768,0,20614608⟩ v ∨
    Row.Holds ⟨-92,0,0,-27,0,1,-1,14,66077863⟩ v :=
  deriveRows (r3028.omitted v hc h sound3028 rfl)
def r3033 : Round := ⟨⟨121,29,82,0,25,26,13,25,22⟩,false,149,95,15,14,11754,3225,217370,3016,196533,34157,2416888,⟨930563,1213835,2261844,2312617,1931041,2491846⟩⟩
theorem sound3033 : r3033.Sound := confirm (p := r3033)
theorem miss3033 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨828027,0,-283272,-210700,-315857,446368,16616,-62465,56958500796⟩ v ∨
    Row.Holds ⟨95,0,0,26,-4,-1,-1,-13,-1233745⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-464,0,2820480⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,4,0,1,13,65374154⟩ v :=
  deriveRows (r3033.omitted v hc h sound3033 rfl)
def r3036 : Round := ⟨⟨117,29,79,0,24,27,9,24,12⟩,false,151,91,18,21,14476,3105,203030,2900,183135,33855,2310780,⟨886640,1160690,2159850,2280284,1726695,2083547⟩⟩
theorem sound3036 : r3036.Sound := confirm (p := r3036)
theorem miss3036 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨770025,0,-274050,-205509,-311088,435000,18869,-55801,54908305795⟩ v ∨
    Row.Holds ⟨91,0,0,27,-15,-1,-3,-18,-1244830⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-532,0,6050132⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,15,0,3,18,65909523⟩ v :=
  deriveRows (r3036.omitted v hc h sound3036 rfl)
def r3040 : Round := ⟨⟨118,29,80,0,23,26,9,23,26⟩,false,151,92,15,10,12874,3135,206570,2929,186441,34035,2344740,⟨904955,1183355,2157513,2276639,1755330,2584931⟩⟩
theorem sound3040 : r3040.Sound := confirm (p := r3040)
theorem miss3040 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨786480,0,-278400,-208374,-308292,439350,17021,-57286,55942994260⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-3,-17,-1197158⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-432,0,2265472⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,3,17,65730780⟩ v :=
  deriveRows (r3040.omitted v hc h sound3040 rfl)
def r3045 : Round := ⟨⟨118,29,80,0,26,26,9,26,26⟩,false,153,92,13,3,9240,3135,206570,2929,186441,34447,2374292,⟨916075,1198187,2287221,2305069,1777524,2617635⟩⟩
theorem sound3045 : r3045.Sound := confirm (p := r3045)
theorem miss3045 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794832,0,-282112,-211260,-312566,445208,17848,-58054,56708498162⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,0,-17,-1196954⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-420,0,517328⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,0,17,65730576⟩ v :=
  deriveRows (r3045.omitted v hc h sound3045 rfl)
def r3051 : Round := ⟨⟨121,29,82,0,29,27,11,29,29⟩,false,150,95,17,12,9911,3225,217370,3016,196533,34366,2432294,⟨936344,1221530,2415964,2363053,1871990,2744993⟩⟩
theorem sound3051 : r3051.Sound := confirm (p := r3051)
theorem miss3051 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨832476,0,-285186,-213641,-313208,449384,15821,-58793,57346491297⟩ v ∨
    Row.Holds ⟨95,0,0,27,2,-1,2,-16,-1233846⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-594,0,2318706⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,-2,0,-2,16,65374255⟩ v :=
  deriveRows (r3051.omitted v hc h sound3051 rfl)
def r3061 : Round := ⟨⟨118,28,80,0,26,26,14,26,26⟩,false,155,93,15,19,12310,3045,199955,2842,180264,34307,2378085,⟨913114,1191238,2272535,2291436,1942324,2598463⟩⟩
theorem sound3061 : r3061.Sound := confirm (p := r3061)
theorem miss3061 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨812466,0,-278124,-208216,-307027,437668,18901,-62572,55949209589⟩ v ∨
    Row.Holds ⟨93,0,0,26,0,-1,0,-12,-1197422⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,3938560⟩ v ∨
    Row.Holds ⟨-93,0,0,-26,0,0,0,12,65731044⟩ v :=
  deriveRows (r3061.omitted v hc h sound3061 rfl)
def r3065 : Round := ⟨⟨116,27,84,2,29,27,9,29,26⟩,false,159,92,19,48,15217,2898,186732,2700,167931,34182,2340000,⟨920610,1152018,2262405,2275642,1771238,2401247⟩⟩
theorem sound3065 : r3065.Sound := confirm (p := r3065)
theorem miss3065 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804744,0,-231408,-132346,-228151,358236,13237,-42508,44748696392⟩ v ∨
    Row.Holds ⟨92,0,0,29,-3,-3,0,-16,-1271415⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-660,0,14910700⟩ v ∨
    Row.Holds ⟨-92,0,0,-29,3,2,0,16,66067179⟩ v :=
  deriveRows (r3065.omitted v hc h sound3065 rfl)
def r3068 : Round := ⟨⟨123,30,84,0,24,27,8,24,27⟩,false,142,96,22,28,15160,3379,231911,3165,210140,33553,2399772,⟨939755,1225280,2230827,2346776,1765717,2660939⟩⟩
theorem sound3068 : r3068.Sound := confirm (p := r3068)
theorem miss3068 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨821316,0,-285525,-215565,-314163,446265,15290,-56448,57563827876⟩ v ∨
    Row.Holds ⟨96,0,0,27,0,-1,-3,-19,-1139667⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-644,0,10110386⟩ v ∨
    Row.Holds ⟨-96,0,0,-27,0,0,3,19,65017934⟩ v :=
  deriveRows (r3068.omitted v hc h sound3068 rfl)
def r4000 : Round := ⟨⟨126,29,90,0,19,20,12,19,38⟩,false,143,100,15,22,15160,3375,235970,3161,213933,33763,2491092,⟨1044365,1349097,2222456,2264520,2052893,3202675⟩⟩
theorem sound4000 : r4000.Sound := confirm (p := r4000)
theorem miss4000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨885208,0,-304732,-240163,-330421,448862,8301,-58477,62456197410⟩ v ∨
    Row.Holds ⟨100,0,0,20,18,-1,-1,-8,-462364⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-368,0,5578144⟩ v ∨
    Row.Holds ⟨-100,0,0,-20,-18,0,1,8,63947418⟩ v :=
  deriveRows (r4000.omitted v hc h sound4000 rfl)
def r5004 : Round := ⟨⟨131,31,93,0,24,17,6,24,24⟩,true,133,104,32,96,14207,3728,271712,3503,247473,33428,2573160,⟨1061688,1372680,2408928,2186363,1872938,2760168⟩⟩
theorem sound5004 : r5004.Sound := confirm (p := r5004)
theorem miss5004 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨903352,0,-310992,-245407,-339809,462396,11431,-54283,63553171008⟩ v ∨
    Row.Holds ⟨104,0,0,17,7,-1,7,-11,-584684⟩ v ∨
    Row.Holds ⟨0,0,0,-194,0,0,-924,0,45470205⟩ v ∨
    Row.Holds ⟨-104,0,0,-17,-7,0,-7,11,63414383⟩ v :=
  deriveRows (r5004.omitted v hc h sound5004 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
end Twice
