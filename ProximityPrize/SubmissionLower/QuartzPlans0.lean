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

/-- Supply nonnegative multiples of the base rows after the case-specific rows
    have been added.  The first step balances the two degree terms. -/
def balanceDegree (r : Row) : Row :=
  r.add ((Row.mk 1 (-1) 0 0 0 0 0 0 964).times r.b.toNat)

def settle (r : Row) : Row :=
  r.add ((Row.mk 0 0 0 (-1) 1 0 1 1 0).times
    (max (-r.j).toNat (max (-r.M).toNat (-r.R).toNat)))

def finishRow (r : Row) : Row :=
  r.add ((Row.mk 0 0 (-1) 1 0 0 0 0 0).times (-r.n).toNat)

/-- The coefficient of x in the ninth base inequality is minus five. -/
def eliminateX (r : Row) : Row :=
  (r.times 5).add ((Row.mk 0 8 3 1 4 (-5) 0 0 (-524284)).times r.x.toNat)

def testedRow (r : Row) := finishRow (settle (balanceDegree r))

theorem narrow {v : Profile} {r : Row} (hc : v.Condition) (hr : r.Holds v)
    (ht : (testedRow r).check = true) : False := by
  have b := base v hc
  have h₀ : (balanceDegree r).Holds v := Row.sum hr (Row.mul b.h0 _)
  have h₁ : (settle (balanceDegree r)).Holds v := Row.sum h₀ (Row.mul b.h5 _)
  have h₂ : (testedRow r).Holds v := Row.sum h₁ (Row.mul b.h4 _)
  exact Row.reject (Row.bounded hc) h₂ ht

theorem edge {v : Profile} {r : Row} (hc : v.Condition) (hr : r.Holds v)
    (ht : (testedRow (eliminateX r)).check = true) : False := by
  apply narrow hc _ ht
  exact Row.sum (Row.mul hr 5) (Row.mul (base v hc).h9 r.x.toNat)

theorem step1 {v : Profile} {r1 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (ok : (testedRow (r1.times k1)).check = true := by decide +kernel) : False :=
  narrow hx (Row.mul h1 k1) ok

theorem step2 {v : Profile} {r1 r2 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ)
    (ok : (testedRow (Row.add (r1.times k1) (r2.times k2))).check = true := by decide +kernel) : False :=
  narrow hx (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok

theorem step3 {v : Profile} {r1 r2 r3 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ)
    (ok : (testedRow (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3)))).check = true := by decide +kernel) : False :=
  narrow hx (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem step4 {v : Profile} {r1 r2 r3 r4 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (testedRow (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4)))).check = true := by decide +kernel) : False :=
  narrow hx (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem step5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (testedRow (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5))))).check = true := by decide +kernel) : False :=
  narrow hx (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem edge3 {v : Profile} {r1 r2 r3 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ)
    (ok : (testedRow (eliminateX (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))))).check = true := by decide +kernel) : False :=
  edge hx (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem edge4 {v : Profile} {r1 r2 r3 r4 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (testedRow (eliminateX (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))))).check = true := by decide +kernel) : False :=
  edge hx (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem edge5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hx : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (testedRow (eliminateX (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))))).check = true := by decide +kernel) : False :=
  edge hx (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

def r191 : Round := ⟨⟨117,28,80,0,21,24,14,21,23⟩,false,155,68,16,32,13939,3016,196533,2814,177072,34124,1576310,⟨913114,1191238,2102092,2219342,1942010,2494878⟩⟩
theorem sound191 : r191.Sound := confirm (p := r191)
theorem miss191 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨744122,0,-278124,-209128,-309660,433356,14878,-63908,56187037767⟩ v ∨
    Row.Holds ⟨68,0,0,24,-1,-1,-3,-10,-1065803⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-425,0,7818657⟩ v ∨
    Row.Holds ⟨-68,0,0,-24,1,0,3,10,65730496⟩ v :=
  deriveRows (r191.omitted v hc h sound191 rfl)
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,28,49,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,12994000552⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1100482⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,25633100⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65634104⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r86 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,13,28,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,13033359816⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1099314⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-462,0,7177268⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65632936⟩ v :=
  deriveRows (r86.omitted v hc h sound86 rfl)
def r35 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,159,75,38,28,10143,2958,189776,2758,170772,34558,1833606,⟨916056,1173765,2160479,2280775,1743014,2143943⟩⟩
theorem sound35 : r35.Sound := confirm (p := r35)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨758244,0,-257709,-173944,-277864,401206,16622,-49725,51042051624⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1150205⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,11469471⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66077040⟩ v :=
  deriveRows (r35.omitted v hc h sound35 rfl)
def r37 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,158,75,42,29,10251,2987,193140,2786,173908,34544,1822524,⟨910684,1189830,2176121,2227848,1947612,1963246⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨768276,0,-279146,-208962,-322646,437402,17183,-65204,56259883260⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1113733⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,13221210⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65909497⟩ v :=
  deriveRows (r37.omitted v hc h sound37 rfl)
def r42 : Round := ⟨⟨118,28,80,0,23,25,12,23,24⟩,false,153,75,47,41,15890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2143790,2228330,1847228,2499490⟩⟩
theorem sound42 : r42.Sound := confirm (p := r42)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-305061,431984,16738,-59611,55193494445⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1197936⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1296,0,32030208⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,2,13,65731558⟩ v :=
  deriveRows (r42.omitted v hc h sound42 rfl)
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,73746,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46086380164⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-997629⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98079520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64482683⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,164,87,23,99,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1529469,1900582⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-51539,46513424819⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1100505⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,92580000⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67338050⟩ v :=
  deriveRows (r17.omitted v hc h sound17 rfl)
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,150,75,19,31,14690,3135,206570,2929,186441,33829,1780524,⟨899395,1175939,2078118,2262424,1813669,2368714⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨756651,0,-276544,-206931,-309264,436421,15161,-58680,55570352558⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1196963⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,9400320⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730585⟩ v :=
  deriveRows (r47.omitted v hc h sound47 rfl)
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,146,75,26,48,29968,3016,196533,2814,177072,32306,1689540,⟨863794,1125664,2019207,2164510,1666380,2197260⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52831120714⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1066479⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,39645018⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65731172⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,164,87,6,42,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1562742,1900582⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46574865835⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1098581⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,11611075⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67336126⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,143,15,28,22,36832,2987,193140,2786,173908,31529,235224,⟨830104,1082580,2014128,2027508,1639290,2152742⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨237711,0,-252476,-188232,-282879,395612,13380,-53188,50817090230⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1113258⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,24565610⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65909022⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r96 : Round := ⟨⟨115,28,81,1,24,25,7,24,20⟩,false,156,75,13,17,15433,2958,189776,2758,170772,33958,1800360,⟨899940,1152720,2122337,2204616,1677186,2271522⟩⟩
theorem sound96 : r96.Sound := confirm (p := r96)
theorem miss96 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨746490,0,-252780,-168988,-270654,393532,14363,-49856,50080010380⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-2,-2,-17,-1149253⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-392,0,3888612⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,1,2,17,66076088⟩ v :=
  deriveRows (r96.omitted v hc h sound96 rfl)
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,135,76,52,41,89078,2353,133978,2175,118975,26205,1466460,⟨658510,856160,1476434,1484192,1259091,1624440⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40305750840⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-349030⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,198283176⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66979788⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,54555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44277970205⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-967562⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,39769137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67336178⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,146,11,60,1000000,7609,3379,231911,3165,210140,34409,176916,⟨1160630,1375475,2126880,2126880,2126880,2393981⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨201583,0,-214845,-63225,-198283,286880,0,0,40293307946⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-192745⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,464027464027⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64071012⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,211,64,53,143,78756,1273,53181,1143,45192,28573,1421320,⟨459475,605005,1431597,1223288,942561,1385399⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28130208685⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1094703⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,612391104⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71264378⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,149,36,42,32,67134,2353,133978,2175,118975,28697,626484,⟨805017,881365,1626250,1553538,1538577,1616604⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨406608,0,-76348,73949,-5672,92324,-15318,-13736,9905369298⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-797678⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,95260308⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67428436⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r69 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,175,45,5,4,50663,2052,109720,1886,96623,30936,901278,⟨757174,921118,1637948,1644983,1524433,1702116⟩⟩
theorem sound69 : r69.Sound := confirm (p := r69)
theorem miss69 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨490842,0,-163944,-74209,-149941,235356,7035,-34130,31222330638⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-598825⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-150,0,1519830⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68016009⟩ v :=
  deriveRows (r69.omitted v hc h sound69 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
