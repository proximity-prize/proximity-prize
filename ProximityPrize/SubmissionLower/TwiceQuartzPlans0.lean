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

theorem combine4 {v : Profile} {r1 r2 r3 r4 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem combine5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem combine6 {v : Profile} {r1 r2 r3 r4 r5 r6 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (h5 : r5.Holds v) (k5 : ℕ)
    (h6 : r6.Holds v) (k6 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok

theorem combine7 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (h5 : r5.Holds v) (k5 : ℕ)
    (h6 : r6.Holds v) (k6 : ℕ)
    (h7 : r7.Holds v) (k7 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok

theorem combine8 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (h5 : r5.Holds v) (k5 : ℕ)
    (h6 : r6.Holds v) (k6 : ℕ)
    (h7 : r7.Holds v) (k7 : ℕ)
    (h8 : r8.Holds v) (k8 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (r8.times k8)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.mul h8 k8)))) ok

theorem combine9 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 r9 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (h2 : r2.Holds v) (k2 : ℕ)
    (h3 : r3.Holds v) (k3 : ℕ)
    (h4 : r4.Holds v) (k4 : ℕ)
    (h5 : r5.Holds v) (k5 : ℕ)
    (h6 : r6.Holds v) (k6 : ℕ)
    (h7 : r7.Holds v) (k7 : ℕ)
    (h8 : r8.Holds v) (k8 : ℕ)
    (h9 : r9.Holds v) (k9 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (Row.add (r8.times k8) (r9.times k9))))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.sum (Row.mul h8 k8) (Row.mul h9 k9))))) ok

def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,211,64,53,143,78756,1273,53181,1143,45192,28573,1421320,⟨459475,605005,1431597,1223288,942561,1385399⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28117607992⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1095144⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,612391104⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71264819⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,170,129,31,71,81286,1771,88550,1617,77231,27797,3411525,⟨597401,759500,1579156,1394712,1177094,1208891⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨174288,0,-162099,-107069,-175540,245476,10135,-32555,31971067330⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-729081⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,187278336⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68932691⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,149,36,42,32,67134,2353,133978,2175,118975,28697,626484,⟨805017,881365,1626250,1553538,1538577,1616604⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨406608,0,-76348,73949,-5672,92324,-15318,-13736,9881091636⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-798524⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,95260308⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67429282⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,164,87,23,99,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1529469,1900582⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-51539,46493018993⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1101144⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,92580000⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67338689⟩ v :=
  deriveRows (r17.omitted v hc h sound17 rfl)
def r27 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,153,65,17,17,9240,3135,206570,2929,186441,34447,1510022,⟨916075,1198187,2184181,2341013,1884071,2583650⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56693548164⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1197388⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-486,0,2993112⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65731010⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,11,25,50530,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50073649586⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-542011⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,15764736⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65730988⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,146,75,20,26,28419,3045,199955,2842,180264,32480,1689540,⟨863794,1125664,2020141,2165742,1938914,2071173⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨746460,0,-261870,-195598,-295191,412090,15681,-65492,52620148614⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1197630⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,16112439⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65731252⟩ v :=
  deriveRows (r41.omitted v hc h sound41 rfl)
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,28,51,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12961246096⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1101454⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,26658424⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65635076⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,126,75,36,267,58735,3161,213933,2954,193312,29036,1467900,⟨866404,1116654,1363404,2806298,1679337,2974924⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨709800,0,-250250,-295916,-168626,369250,49166,52629,51119527234⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-473939⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,582396428⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64483277⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,91,80,4476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61127834398⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1048003⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33340248⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64664128⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,73746,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46065311200⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-998412⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98079520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64483466⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r77 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,153,102,14,7,15890,3045,199955,2842,180264,33901,2661705,⟨1075269,1176666,2077704,2228330,1969201,1559242⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796197,0,-101397,100970,-42833,126875,-18879,-12079,13142666719⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1099702⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-495,0,1906560⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65633324⟩ v :=
  deriveRows (r77.omitted v hc h sound77 rfl)
def r95 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,149,11,11,1000000,7002,3315,228440,3103,206886,34691,174844,⟨1165883,1378034,2129633,2191072,2129633,2394332⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨206757,0,-212151,-49836,-203260,285789,-7943,-7943,39684196302⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-323674⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-48,0,84000084000⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64070870⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r132 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,153,102,14,17,15890,3045,199955,2842,180264,33901,2661705,⟨1075269,1176666,2112290,2228330,1969201,1559242⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796197,0,-101397,100970,-42833,126875,-19564,-12079,13132259112⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1100009⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-510,0,4289760⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65633631⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r138 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,160,75,15,24,15136,2870,183484,2673,164907,34193,1795092,⟨907135,1158906,2098039,2216113,1787941,2111422⟩⟩
theorem sound138 : r138.Sound := confirm (p := r138)
theorem miss138 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨769383,0,-251771,-168189,-271432,390814,15495,-50530,49892586922⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1150178⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-432,0,6053600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66077013⟩ v :=
  deriveRows (r138.omitted v hc h sound138 rfl)
def r191 : Round := ⟨⟨117,28,80,0,21,24,14,21,23⟩,false,155,68,16,32,13939,3016,196533,2814,177072,34124,1576310,⟨913114,1191238,2102092,2219342,1942010,2494878⟩⟩
theorem sound191 : r191.Sound := confirm (p := r191)
theorem miss191 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨744122,0,-278124,-209128,-309660,433356,14878,-63908,56162468487⟩ v ∨
    Row.Holds ⟨68,0,0,24,-1,-1,-3,-10,-1066523⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-425,0,7818657⟩ v ∨
    Row.Holds ⟨-68,0,0,-24,1,0,3,10,65731216⟩ v :=
  deriveRows (r191.omitted v hc h sound191 rfl)
def r201 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,14812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,63007898899⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-330545⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,207340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63946670⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r1006 : Round := ⟨⟨102,24,94,8,29,22,9,29,30⟩,false,181,80,18,32,24018,2275,129025,2100,114400,33775,2020680,⟨950065,1039805,1942830,1969465,1814075,1972428⟩⟩
theorem sound1006 : r1006.Sound := confirm (p := r1006)
theorem miss1006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681320,0,-89740,83590,-2963,107800,-7140,-13485,11765069915⟩ v ∨
    Row.Holds ⟨80,0,0,30,0,-9,-1,-5,-797920⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-627,0,15058032⟩ v ∨
    Row.Holds ⟨-80,0,0,-30,0,8,1,5,67428678⟩ v :=
  deriveRows (r1006.omitted v hc h sound1006 rfl)
def r1014 : Round := ⟨⟨101,24,94,8,31,20,7,31,19⟩,false,183,79,16,22,22779,2250,126475,2076,112048,33918,2008200,⟨960153,1050847,2031865,1919000,1760651,1627555⟩⟩
theorem sound1014 : r1014.Sound := confirm (p := r1014)
theorem miss1014 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨671322,0,-90694,81551,-13817,106488,-11111,-11241,12063695653⟩ v ∨
    Row.Holds ⟨79,0,0,28,-9,-9,3,-5,-666559⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-595,0,8905807⟩ v ∨
    Row.Holds ⟨-79,0,0,-28,9,8,-3,5,67428388⟩ v :=
  deriveRows (r1014.omitted v hc h sound1014 rfl)
def r3001 : Round := ⟨⟨121,29,85,1,27,26,11,27,22⟩,false,148,95,13,18,13597,3225,217370,3016,196533,33948,2401482,⟨943301,1206140,2285963,2298005,1877054,2409147⟩⟩
theorem sound3001 : r3001.Sound := confirm (p := r3001)
theorem miss3001 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨823578,0,-262839,-175269,-280882,409404,12042,-54321,52076928217⟩ v ∨
    Row.Holds ⟨95,0,0,27,-5,-2,0,-14,-1223007⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-434,0,3616270⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,5,1,0,14,65363416⟩ v :=
  deriveRows (r3001.omitted v hc h sound3001 rfl)
def r3004 : Round := ⟨⟨119,29,107,9,31,28,7,31,24⟩,false,149,93,15,13,14923,3165,210140,2958,189776,33801,2348910,⟨1064718,1168523,2135940,2320188,1923357,1894599⟩⟩
theorem sound3004 : r3004.Sound := confirm (p := r3004)
theorem miss3004 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794583,0,-103805,98972,-13824,133575,-18558,-8781,13436819409⟩ v ∨
    Row.Holds ⟨93,0,0,37,-13,-10,-6,-12,-1231052⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-560,0,3342304⟩ v ∨
    Row.Holds ⟨-93,0,0,-37,13,9,6,12,65633603⟩ v :=
  deriveRows (r3004.omitted v hc h sound3004 rfl)
def r3007 : Round := ⟨⟨119,29,104,8,26,28,9,26,11⟩,false,151,93,14,8,11272,3165,210140,2958,189776,34215,2378880,⟨1057955,1183355,2019741,2349488,1989056,1572080⟩⟩
theorem sound3007 : r3007.Sound := confirm (p := r3007)
theorem miss3007 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803115,0,-125400,65607,-77967,169980,-12403,-15933,18558489460⟩ v ∨
    Row.Holds ⟨93,0,0,36,-25,-9,-10,-11,-1241641⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-450,0,1521450⟩ v ∨
    Row.Holds ⟨-93,0,0,-36,25,8,10,11,65644192⟩ v :=
  deriveRows (r3007.omitted v hc h sound3007 rfl)
def r3012 : Round := ⟨⟨118,29,80,0,24,26,8,24,26⟩,false,151,92,15,16,12874,3135,206570,2929,186441,34035,2344740,⟨904955,1183355,2191209,2276639,1720835,2584931⟩⟩
theorem sound3012 : r3012.Sound := confirm (p := r3012)
theorem miss3012 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨786480,0,-278400,-208374,-308292,439350,17360,-56826,55937752870⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-2,-18,-1197312⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-448,0,3501184⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,2,18,65730934⟩ v :=
  deriveRows (r3012.omitted v hc h sound3012 rfl)
def r3020 : Round := ⟨⟨117,29,79,0,24,27,8,24,26⟩,false,152,91,14,12,12668,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2173178,2294517,1703088,2565016⟩⟩
theorem sound3020 : r3020.Sound := confirm (p := r3020)
theorem miss3020 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-304559,437900,19159,-55711,55291708131⟩ v ∨
    Row.Holds ⟨91,0,0,27,-1,-1,-3,-19,-1244506⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-420,0,2469870⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,1,0,3,19,65909199⟩ v :=
  deriveRows (r3020.omitted v hc h sound3020 rfl)
def r3023 : Round := ⟨⟨118,29,80,0,24,26,8,24,26⟩,false,153,92,16,11,9240,3135,206570,2929,186441,34447,2374292,⟨916075,1198187,2218247,2305069,1742601,2617635⟩⟩
theorem sound3023 : r3023.Sound := confirm (p := r3023)
theorem miss3023 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794832,0,-282112,-211260,-312566,445208,17928,-57578,56699404154⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-2,-18,-1197218⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-476,0,1884552⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,2,18,65730840⟩ v :=
  deriveRows (r3023.omitted v hc h sound3023 rfl)
def r3027 : Round := ⟨⟨117,29,79,0,26,27,8,26,20⟩,false,152,91,14,14,12668,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2241417,2294517,1703088,2363765⟩⟩
theorem sound3027 : r3027.Sound := confirm (p := r3027)
theorem miss3027 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-307668,437900,19040,-55711,55289119571⟩ v ∨
    Row.Holds ⟨91,0,0,27,-7,-1,-1,-19,-1244582⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,2849850⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,7,0,1,19,65909275⟩ v :=
  deriveRows (r3027.omitted v hc h sound3027 rfl)
def r3032 : Round := ⟨⟨117,28,79,0,27,26,14,27,17⟩,false,157,92,17,20,10377,3016,196533,2814,177072,34528,2372646,⟨905312,1182680,2302523,2287060,1936152,2287884⟩⟩
theorem sound3032 : r3032.Sound := confirm (p := r3032)
theorem miss3032 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803930,0,-277368,-206652,-311576,438984,19065,-63428,55664534753⟩ v ∨
    Row.Holds ⟨92,0,0,26,-9,-1,1,-12,-1244839⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-558,0,3921750⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,9,0,-1,12,65909532⟩ v :=
  deriveRows (r3032.omitted v hc h sound3032 rfl)
def r3035 : Round := ⟨⟨117,29,79,0,23,27,9,23,27⟩,false,153,91,13,8,10860,3105,203030,2900,183135,34265,2339916,⟨897542,1175246,2152623,2308750,1748537,2614970⟩⟩
theorem sound3035 : r3035.Sound := confirm (p := r3035)
theorem miss3035 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨778199,0,-277704,-208349,-306220,440800,19067,-56557,55668630162⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-4,-18,-1244375⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-378,0,1368108⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,4,18,65909068⟩ v :=
  deriveRows (r3035.omitted v hc h sound3035 rfl)
def r3038 : Round := ⟨⟨118,29,80,0,23,26,13,23,25⟩,false,149,92,18,19,16507,3135,206570,2929,186441,33623,2315188,⟨893835,1168523,2130845,2248209,1872217,2519066⟩⟩
theorem sound3038 : r3038.Sound := confirm (p := r3038)
theorem miss3038 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨778128,0,-274688,-205488,-304480,433492,16495,-61107,55174934991⟩ v ∨
    Row.Holds ⟨92,0,0,26,-1,-1,-3,-13,-1197443⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-513,0,6271900⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,1,0,3,13,65731065⟩ v :=
  deriveRows (r3038.omitted v hc h sound3038 rfl)
def r3044 : Round := ⟨⟨118,29,80,0,25,26,9,25,26⟩,false,151,92,15,10,12874,3135,206570,2929,186441,34035,2344740,⟨904955,1183355,2225133,2276639,1755330,2584931⟩⟩
theorem sound3044 : r3044.Sound := confirm (p := r3044)
theorem miss3044 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨786480,0,-278400,-208374,-308292,439350,17471,-57286,55942313560⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-1,-17,-1197178⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-464,0,2265472⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,1,17,65730800⟩ v :=
  deriveRows (r3044.omitted v hc h sound3044 rfl)
def r3048 : Round := ⟨⟨121,29,82,0,30,26,15,30,11⟩,false,147,95,14,11,15441,3225,217370,3016,196533,33739,2386076,⟨919001,1198445,2406610,2283393,1977489,2096510⟩⟩
theorem sound3048 : r3048.Sound := confirm (p := r3048)
theorem miss3048 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨819129,0,-279444,-207734,-319202,440336,11739,-65225,56175240472⟩ v ∨
    Row.Holds ⟨95,0,0,26,-15,-1,4,-11,-1233755⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-510,0,2779020⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,15,0,-4,11,65374164⟩ v :=
  deriveRows (r3048.omitted v hc h sound3048 rfl)
def r3060 : Round := ⟨⟨118,28,80,0,26,26,14,26,15⟩,false,152,93,19,26,17680,3045,199955,2842,180264,33698,2334228,⟨896674,1169380,2231612,2249538,1906450,2185775⟩⟩
theorem sound3060 : r3060.Sound := confirm (p := r3060)
theorem miss3060 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799686,0,-272706,-204010,-306915,429142,17926,-61288,54832136916⟩ v ∨
    Row.Holds ⟨93,0,0,26,-11,-1,0,-12,-1197708⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-600,0,9546120⟩ v ∨
    Row.Holds ⟨-93,0,0,-26,11,0,0,12,65731330⟩ v :=
  deriveRows (r3060.omitted v hc h sound3060 rfl)
def r3064 : Round := ⟨⟨118,27,80,0,26,25,10,26,26⟩,false,155,94,24,46,18959,2954,193312,2754,174060,33754,2351090,⟨899010,1169280,2229704,2213822,1762907,2545914⟩⟩
theorem sound3064 : r3064.Sound := confirm (p := r3064)
theorem miss3064 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨821786,0,-270270,-200692,-298338,424116,17872,-55395,54350956064⟩ v ∨
    Row.Holds ⟨94,0,0,25,1,-1,1,-15,-1198358⟩ v ∨
    Row.Holds ⟨0,0,0,-94,0,0,-750,0,22274475⟩ v ∨
    Row.Holds ⟨-94,0,0,-25,-1,0,-1,15,65731980⟩ v :=
  deriveRows (r3064.omitted v hc h sound3064 rfl)
def r3067 : Round := ⟨⟨126,30,86,0,26,27,11,26,27⟩,false,141,99,14,20,12482,3472,243536,3255,221030,33852,2484450,⟨970376,1262276,2346943,2395379,1913139,2716737⟩⟩
theorem sound3067 : r3067.Sound := confirm (p := r3067)
theorem miss3067 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866898,0,-291900,-219099,-321358,455700,14584,-59392,58894637320⟩ v ∨
    Row.Holds ⟨99,0,0,27,0,-1,-1,-16,-1175766⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-450,0,3931200⟩ v ∨
    Row.Holds ⟨-99,0,0,-27,0,0,1,16,64660820⟩ v :=
  deriveRows (r3067.omitted v hc h sound3067 rfl)
def r3070 : Round := ⟨⟨104,25,71,0,27,22,9,27,15⟩,false,178,81,24,52,18066,2405,139360,2225,123950,34265,2081313,⟨815493,1067718,2163432,2012319,1619400,2056322⟩⟩
theorem sound3070 : r3070.Sound := confirm (p := r3070)
theorem miss3070 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨694152,0,-252225,-190771,-283858,393825,20212,-52526,50805365493⟩ v ∨
    Row.Holds ⟨81,0,0,22,-7,-1,5,-13,-968953⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-775,0,23934800⟩ v ∨
    Row.Holds ⟨-81,0,0,-22,7,0,-5,13,67337569⟩ v :=
  deriveRows (r3070.omitted v hc h sound3070 rfl)
def r5000 : Round := ⟨⟨121,29,87,0,23,10,5,23,5⟩,true,147,95,25,63,15441,3225,217370,3016,196533,33739,2386076,⟨1012796,1313410,2316994,1904129,1773963,2063641⟩⟩
theorem sound5000 : r5000.Sound := confirm (p := r5000)
theorem miss5000 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨819129,0,-300614,-253329,-328207,440336,25742,-38529,61635093741⟩ v ∨
    Row.Holds ⟨95,0,0,10,-5,-1,13,-5,-343164⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-702,0,25690496⟩ v ∨
    Row.Holds ⟨-95,0,0,-10,5,0,-13,5,64483573⟩ v :=
  deriveRows (r5000.omitted v hc h sound5000 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
end Twice
