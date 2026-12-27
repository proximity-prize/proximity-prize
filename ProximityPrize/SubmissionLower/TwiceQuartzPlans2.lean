import ProximityPrize.SubmissionLower.TwiceSky081
set_option linter.all false
set_option Elab.async false
namespace Twice
set_option autoImplicit false
set_option Elab.async false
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

def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,34167,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,43976811214⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-312632⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,566284875⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69302668⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,149,36,42,32,69634,2353,133978,2175,118975,28697,626484,⟨805017,881365,1626250,1553538,1538577,1616604⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨406608,0,-76348,73949,-5672,92324,-15318,-13736,9854116456⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-799464⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,98807808⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67430222⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,164,87,6,42,41077,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1562742,1900582⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46531786869⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1099930⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,12363575⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67337475⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,159,10,19,34,34281,2646,161910,2457,144846,32508,149847,⟨815226,1063760,1980647,1997992,1661223,2177659⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50045991446⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1041804⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,23995300⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66623994⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,143,15,28,22,39332,2987,193140,2786,173908,31529,235224,⟨830104,1082580,2014128,2027508,1639290,2152742⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨237711,0,-252476,-188232,-282879,395612,13380,-53188,50769765201⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1114759⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,26233110⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65910523⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,28,49,20180,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,12925492518⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1102515⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,29258100⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65636137⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,143,10,60,200,19191,3345,232190,3132,210395,33591,149472,⟨1044365,1349097,2001031,2004175,2052458,3198017⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62381474146⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-335885⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,235276329⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63952010⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,117,127,11,12,60930,3472,243536,3255,221030,28644,2941776,⟨834476,1079816,1859643,2009666,1599566,2249639⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49568413396⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-997903⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,9504768⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64482957⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r94 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,10,1000000,9924,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨737739,0,-250272,-154679,-237501,344178,0,0,49137023728⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-94885⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,109142109142⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64628507⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r132 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,153,102,14,17,18390,3045,199955,2842,180264,33901,2661705,⟨1075269,1176666,2112290,2228330,1969201,1559242⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796197,0,-101397,100970,-42833,126875,-19564,-12079,13095985042⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1101079⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-510,0,4964760⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65634701⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r188 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,30687,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53199096719⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1066551⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1472880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65731244⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r1004 : Round := ⟨⟨126,29,87,0,27,18,16,27,25⟩,false,141,100,24,53,21436,3375,235970,3161,213933,33335,2458140,⟨974690,1262950,2369090,2081170,2079912,2632407⟩⟩
theorem sound1004 : r1004.Sound := confirm (p := r1004)
theorem miss1004 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨875360,0,-288260,-218190,-317892,442540,12095,-65412,58409313520⟩ v ∨
    Row.Holds ⟨100,0,0,18,7,-1,9,-2,-999444⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-775,0,28935900⟩ v ∨
    Row.Holds ⟨-100,0,0,-18,-7,0,-9,2,64484498⟩ v :=
  deriveRows (r1004.omitted v hc h sound1004 rfl)
def r1010 : Round := ⟨⟨124,29,87,0,26,22,13,26,22⟩,false,142,98,20,32,22592,3315,228440,3103,206886,33207,2407875,⟨981041,1271360,2347731,2225575,1987079,2547467⟩⟩
theorem sound1010 : r1010.Sound := confirm (p := r1010)
theorem miss1010 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨846411,0,-290319,-223661,-321892,437523,10672,-60367,59177142697⟩ v ∨
    Row.Holds ⟨98,0,0,22,0,-1,4,-9,-736575⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-630,0,15654870⟩ v ∨
    Row.Holds ⟨-98,0,0,-22,0,0,-4,9,64483771⟩ v :=
  deriveRows (r1010.omitted v hc h sound1010 rfl)
def r3001 : Round := ⟨⟨121,29,85,1,27,26,11,27,22⟩,false,148,95,13,18,16097,3225,217370,3016,196533,33948,2401482,⟨943301,1206140,2285963,2298005,1877054,2409147⟩⟩
theorem sound3001 : r3001.Sound := confirm (p := r3001)
theorem miss3001 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨823578,0,-262839,-175269,-280882,409404,12042,-54321,52048072417⟩ v ∨
    Row.Holds ⟨95,0,0,27,-5,-2,0,-14,-1223857⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-434,0,4281270⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,5,1,0,14,65364266⟩ v :=
  deriveRows (r3001.omitted v hc h sound3001 rfl)
def r3005 : Round := ⟨⟨120,29,105,8,27,27,8,27,35⟩,false,149,94,12,6,15838,3195,213740,2987,193140,33979,2382810,⟨1064718,1191090,2058702,2316383,1958670,2356465⟩⟩
theorem sound3005 : r3005.Sound := confirm (p := r3005)
theorem miss3005 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811216,0,-126372,63972,-40082,170244,-14151,-16056,18864233371⟩ v ∨
    Row.Holds ⟨94,0,0,35,0,-9,-8,-11,-1195259⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-403,0,1441076⟩ v ∨
    Row.Holds ⟨-94,0,0,-35,0,8,8,11,65466739⟩ v :=
  deriveRows (r3005.omitted v hc h sound3005 rfl)
def r3011 : Round := ⟨⟨117,29,79,0,24,27,8,24,27⟩,false,152,91,13,9,15168,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2173178,2294517,1703088,2598635⟩⟩
theorem sound3011 : r3011.Sound := confirm (p := r3011)
theorem miss3011 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-304118,437900,19159,-55711,55268172671⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-3,-19,-1245197⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-392,0,2123240⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,3,19,65909890⟩ v :=
  deriveRows (r3011.omitted v hc h sound3011 rfl)
def r3027 : Round := ⟨⟨117,29,79,0,26,27,8,26,20⟩,false,152,91,14,14,15168,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2241417,2294517,1703088,2363765⟩⟩
theorem sound3027 : r3027.Sound := confirm (p := r3027)
theorem miss3027 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-307668,437900,19040,-55711,55262212171⟩ v ∨
    Row.Holds ⟨91,0,0,27,-7,-1,-1,-19,-1245372⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,3412350⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,7,0,1,19,65910065⟩ v :=
  deriveRows (r3027.omitted v hc h sound3027 rfl)
def r3032 : Round := ⟨⟨117,28,79,0,27,26,14,27,17⟩,false,157,92,17,20,12877,3016,196533,2814,177072,34528,2372646,⟨905312,1182680,2302523,2287060,1936152,2287884⟩⟩
theorem sound3032 : r3032.Sound := confirm (p := r3032)
theorem miss3032 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803930,0,-277368,-206652,-311576,438984,19065,-63428,55637257633⟩ v ∨
    Row.Holds ⟨92,0,0,26,-9,-1,1,-12,-1245629⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-558,0,4866750⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,9,0,-1,12,65910322⟩ v :=
  deriveRows (r3032.omitted v hc h sound3032 rfl)
def r3042 : Round := ⟨⟨118,29,80,0,0,26,10,0,21⟩,false,153,92,18,1000000,11740,3135,206570,2929,186441,34447,2374292,⟨916075,1198187,1475891,2305069,1812786,2447933⟩⟩
theorem sound3042 : r3042.Sound := confirm (p := r3042)
theorem miss3042 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794832,0,-282112,-211260,-315099,445208,-66444,-58869,56679149318⟩ v ∨
    Row.Holds ⟨92,0,0,26,-5,-1,-26,-16,-1197806⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-76,0,223022223022⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,5,0,26,16,65731428⟩ v :=
  deriveRows (r3042.omitted v hc h sound3042 rfl)
def r3051 : Round := ⟨⟨121,29,82,0,29,27,11,29,29⟩,false,150,95,17,12,12411,3225,217370,3016,196533,34366,2432294,⟨936344,1221530,2415964,2363053,1871990,2744993⟩⟩
theorem sound3051 : r3051.Sound := confirm (p := r3051)
theorem miss3051 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨832476,0,-285186,-213641,-313208,449384,15821,-58793,57318311177⟩ v ∨
    Row.Holds ⟨95,0,0,27,2,-1,2,-16,-1234666⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-594,0,2903706⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,-2,0,-2,16,65375075⟩ v :=
  deriveRows (r3051.omitted v hc h sound3051 rfl)
def r3064 : Round := ⟨⟨118,27,80,0,26,25,10,26,26⟩,false,155,94,24,46,21459,2954,193312,2754,174060,33754,2351090,⟨899010,1169280,2229704,2213822,1762907,2545914⟩⟩
theorem sound3064 : r3064.Sound := confirm (p := r3064)
theorem miss3064 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨821786,0,-270270,-200692,-298338,424116,17872,-55395,54323952864⟩ v ∨
    Row.Holds ⟨94,0,0,25,1,-1,1,-15,-1199158⟩ v ∨
    Row.Holds ⟨0,0,0,-94,0,0,-750,0,25211975⟩ v ∨
    Row.Holds ⟨-94,0,0,-25,-1,0,-1,15,65732780⟩ v :=
  deriveRows (r3064.omitted v hc h sound3064 rfl)
def r3067 : Round := ⟨⟨126,30,86,0,26,27,11,26,27⟩,false,141,99,14,20,14982,3472,243536,3255,221030,33852,2484450,⟨970376,1262276,2346943,2395379,1913139,2716737⟩⟩
theorem sound3067 : r3067.Sound := confirm (p := r3067)
theorem miss3067 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866898,0,-291900,-219099,-321358,455700,14584,-59392,58865524600⟩ v ∨
    Row.Holds ⟨99,0,0,27,0,-1,-1,-16,-1176626⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-450,0,4718700⟩ v ∨
    Row.Holds ⟨-99,0,0,-27,0,0,1,16,64661680⟩ v :=
  deriveRows (r3067.omitted v hc h sound3067 rfl)
def r4000 : Round := ⟨⟨126,29,90,0,19,20,12,19,38⟩,false,143,100,15,22,17660,3375,235970,3161,213933,33763,2491092,⟨1044365,1349097,2222456,2264520,2052893,3202675⟩⟩
theorem sound4000 : r4000.Sound := confirm (p := r4000)
theorem miss4000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨885208,0,-304732,-240163,-330421,448862,8301,-58477,62425810710⟩ v ∨
    Row.Holds ⟨100,0,0,20,18,-1,-1,-8,-463264⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-368,0,6498144⟩ v ∨
    Row.Holds ⟨-100,0,0,-20,-18,0,1,8,63948318⟩ v :=
  deriveRows (r4000.omitted v hc h sound4000 rfl)
def r5004 : Round := ⟨⟨131,31,93,0,24,17,6,24,24⟩,true,133,104,32,96,16707,3728,271712,3503,247473,33428,2573160,⟨1061688,1372680,2408928,2186363,1872938,2760168⟩⟩
theorem sound5004 : r5004.Sound := confirm (p := r5004)
theorem miss5004 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨903352,0,-310992,-245407,-339809,462396,11431,-54283,63522082968⟩ v ∨
    Row.Holds ⟨104,0,0,17,7,-1,7,-11,-585614⟩ v ∨
    Row.Holds ⟨0,0,0,-194,0,0,-924,0,53472705⟩ v ∨
    Row.Holds ⟨-104,0,0,-17,-7,0,-7,11,63415313⟩ v :=
  deriveRows (r5004.omitted v hc h sound5004 rfl)
def r6002 : Round := ⟨⟨131,31,112,8,27,30,17,27,27⟩,false,131,93,5,0,20678,3728,271712,3503,247473,32978,2183082,⟨1103952,1241930,2097610,2441835,2308499,2141472⟩⟩
theorem sound6002 : r6002.Sound := confirm (p := r6002)
theorem miss6002 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨883872,0,-137978,53259,-62395,191566,-18533,-31554,21196031882⟩ v ∨
    Row.Holds ⟨93,0,0,38,-11,-9,-11,-5,-1388107⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-186,0,124056⟩ v ∨
    Row.Holds ⟨-93,0,0,-38,11,8,11,5,64217806⟩ v :=
  deriveRows (r6002.omitted v hc h sound6002 rfl)
def r6013 : Round := ⟨⟨121,29,82,0,26,26,13,26,30⟩,false,145,95,8,6,21627,3225,217370,3016,196533,33321,2355264,⟨907439,1183055,2238999,2254169,1881705,2690704⟩⟩
theorem sound6013 : r6013.Sound := confirm (p := r6013)
theorem miss6013 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810231,0,-275616,-204768,-303251,434304,15170,-60709,55376794132⟩ v ∨
    Row.Holds ⟨95,0,0,26,4,-1,0,-13,-1234221⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-270,0,1362375⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,-4,0,0,13,65374630⟩ v :=
  deriveRows (r6013.omitted v hc h sound6013 rfl)
def r6017 : Round := ⟨⟨121,29,82,0,26,26,13,26,33⟩,false,144,94,8,7,23471,3225,217370,3016,196533,33112,2306835,⟨901658,1175360,2224712,2239557,1869371,2771306⟩⟩
theorem sound6017 : r6017.Sound := confirm (p := r6017)
theorem miss6017 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨805693,0,-273702,-203285,-299965,431288,14845,-60270,54983776549⟩ v ∨
    Row.Holds ⟨94,0,0,26,7,-1,0,-13,-1234271⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-270,0,1689768⟩ v ∨
    Row.Holds ⟨-94,0,0,-26,-7,0,0,13,65374680⟩ v :=
  deriveRows (r6017.omitted v hc h sound6017 rfl)
def r6020 : Round := ⟨⟨120,28,81,0,29,27,13,29,16⟩,false,148,105,8,9,24206,3103,206886,2898,186732,33238,2683464,⟨892720,1162318,2311410,2260366,1852660,2196643⟩⟩
theorem sound6020 : r6020.Sound := confirm (p := r6020)
theorem miss6020 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨806526,0,-269598,-200622,-301895,426006,15432,-57626,54079652400⟩ v ∨
    Row.Holds ⟨105,0,0,27,-11,-1,2,-14,-1281610⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-297,0,2178360⟩ v ∨
    Row.Holds ⟨-105,0,0,-27,11,0,-2,14,65553090⟩ v :=
  deriveRows (r6020.omitted v hc h sound6020 rfl)
def r6025 : Round := ⟨⟨119,29,104,8,28,28,9,28,11⟩,false,152,93,12,6,11946,3165,210140,2958,189776,34422,2393865,⟨1064423,1190771,2100624,2364138,2001585,1582151⟩⟩
theorem sound6025 : r6025.Sound := confirm (p := r6025)
theorem miss6025 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨807381,0,-126348,65825,-78563,171282,-11862,-16089,18684352936⟩ v ∨
    Row.Holds ⟨93,0,0,36,-25,-9,-8,-11,-1242569⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-416,0,1086904⟩ v ∨
    Row.Holds ⟨-93,0,0,-36,25,8,8,11,65645120⟩ v :=
  deriveRows (r6025.omitted v hc h sound6025 rfl)
def r6030 : Round := ⟨⟨128,30,87,0,23,27,17,23,3⟩,false,126,104,3,2,40923,3534,251441,3315,228440,30909,2389260,⟨892418,1156793,2052962,2186565,1939834,1759550⟩⟩
theorem sound6030 : r6030.Sound := confirm (p := r6030)
theorem miss6030 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825276,0,-264375,-195229,-314801,414375,9967,-62359,53134011808⟩ v ∨
    Row.Holds ⟨104,0,0,27,-24,-1,-4,-10,-1259634⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-108,0,491052⟩ v ∨
    Row.Holds ⟨-104,0,0,-27,24,0,4,10,64482546⟩ v :=
  deriveRows (r6030.omitted v hc h sound6030 rfl)
def r6036 : Round := ⟨⟨119,28,104,8,35,27,10,35,16⟩,false,150,74,11,16,22175,3074,203406,2870,183484,33470,1703830,⟨1036170,1154808,2280431,2257784,1973486,1680480⟩⟩
theorem sound6036 : r6036.Sound := confirm (p := r6036)
theorem miss6036 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨772950,0,-118638,68474,-58626,159870,-22647,-16932,17290204226⟩ v ∨
    Row.Holds ⟨74,0,0,35,-19,-9,0,-9,-1242914⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-468,0,4523292⟩ v ∨
    Row.Holds ⟨-74,0,0,-35,19,8,0,9,65645465⟩ v :=
  deriveRows (r6036.omitted v hc h sound6036 rfl)
def r6041 : Round := ⟨⟨116,28,84,2,26,27,10,26,23⟩,false,149,98,9,16,28700,2987,193140,2786,173908,32735,2458211,⟨880234,1103615,2070887,2180591,1732617,2206959⟩⟩
theorem sound6041 : r6041.Sound := confirm (p := r6041)
theorem miss6041 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨749819,0,-223381,-127661,-222778,346858,11499,-43051,43145593205⟩ v ∨
    Row.Holds ⟨98,0,0,29,-6,-3,-3,-15,-1270989⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-300,0,4878660⟩ v ∨
    Row.Holds ⟨-98,0,0,-29,6,2,3,15,66066753⟩ v :=
  deriveRows (r6041.omitted v hc h sound6041 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end

end Twice
