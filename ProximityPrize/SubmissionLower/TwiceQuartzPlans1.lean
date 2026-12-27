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

def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,55,114,63013,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11296687134⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-809702⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,405790840⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70979377⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,135,76,52,41,91578,2353,133978,2175,118975,26205,1466460,⟨658510,856160,1476434,1484192,1259091,1624440⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40269404505⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-350417⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,203848176⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66981175⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,57055,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44237589239⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-968911⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,41591637⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67337527⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r27 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,153,65,17,17,11740,3135,206570,2929,186441,34447,1510022,⟨916075,1198187,2184181,2341013,1884071,2583650⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56665990564⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1198188⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-486,0,3803112⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65731810⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,11,25,53030,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50049349586⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-542811⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,16544736⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65731788⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,28,51,20180,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12925189236⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1102524⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,30428424⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65636146⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,146,11,60,1000000,10109,3379,231911,3165,210140,34409,176916,⟨1160630,1375475,2126880,2126880,2126880,2393981⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨201583,0,-214845,-63225,-198283,286880,0,0,40225315762⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-194721⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,616527616527⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64072988⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,132,75,78,63,44586,3277,228375,3066,206808,30918,1534392,⟨921330,1187260,2000092,2007668,1910857,2241986⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784458,0,-265930,-202048,-296154,401646,7576,-57779,54009226484⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-821822⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,225416704⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64306876⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
def r68 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,15,28,18811,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨807540,0,-300150,-233094,-330560,449190,7395,-61554,61294821170⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-641843⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,8727376⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64126897⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
def r131 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,12,13,15374,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55916957485⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1197923⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-325,0,2797704⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65731545⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r162 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,154,75,16,18,16600,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2277470,1858751,2515121⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-206814,-305859,434826,18756,-58737,55553395246⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198204⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-493,0,5361154⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65731826⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r201 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,17312,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62977475299⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-331445⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,242340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63947570⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r1008 : Round := ⟨⟨128,29,89,0,26,17,16,26,26⟩,false,138,102,18,30,24126,3435,243620,3219,221096,33027,2474397,⟨992272,1282301,2350488,2066130,2095930,2680565⟩⟩
theorem sound1008 : r1008.Sound := confirm (p := r1008)
theorem miss1008 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨894357,0,-290029,-222370,-317192,441003,12885,-62827,58942349309⟩ v ∨
    Row.Holds ⟨102,0,0,17,9,-1,9,-1,-904029⟩ v ∨
    Row.Holds ⟨0,0,0,-62,0,0,-570,0,14209036⟩ v ∨
    Row.Holds ⟨-102,0,0,-17,-9,0,-9,1,64126941⟩ v :=
  deriveRows (r1008.omitted v hc h sound1008 rfl)
def r3000 : Round := ⟨⟨119,29,80,0,28,28,12,28,23⟩,false,149,93,17,20,17423,3165,210140,2958,189776,33801,2348910,⟨893835,1168523,2301854,2320188,1837225,2454783⟩⟩
theorem sound3000 : r3000.Sound := confirm (p := r3000)
theorem miss3000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794583,0,-274688,-205237,-303600,437784,18334,-57853,54906990768⟩ v ∨
    Row.Holds ⟨93,0,0,28,-5,-1,0,-16,-1329445⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-576,0,6585138⟩ v ∨
    Row.Holds ⟨-93,0,0,-28,5,0,0,16,65731996⟩ v :=
  deriveRows (r3000.omitted v hc h sound3000 rfl)
def r3003 : Round := ⟨⟨120,29,81,0,27,27,11,27,27⟩,false,149,94,16,25,15838,3195,213740,2987,193140,33979,2382810,⟨912110,1191090,2298968,2316383,1831105,2623963⟩⟩
theorem sound3003 : r3003.Sound := confirm (p := r3003)
theorem miss3003 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811216,0,-278980,-207860,-307580,442076,17415,-58386,55914521188⟩ v ∨
    Row.Holds ⟨94,0,0,27,0,-1,0,-16,-1282224⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-527,0,6999512⟩ v ∨
    Row.Holds ⟨-94,0,0,-27,0,0,0,16,65553704⟩ v :=
  deriveRows (r3003.omitted v hc h sound3003 rfl)
def r3007 : Round := ⟨⟨119,29,104,8,26,28,9,26,11⟩,false,151,93,14,8,13772,3165,210140,2958,189776,34215,2378880,⟨1057955,1183355,2019741,2349488,1989056,1572080⟩⟩
theorem sound3007 : r3007.Sound := confirm (p := r3007)
theorem miss3007 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803115,0,-125400,65607,-77967,169980,-12403,-15933,18522905860⟩ v ∨
    Row.Holds ⟨93,0,0,36,-25,-9,-10,-11,-1242681⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-450,0,1858950⟩ v ∨
    Row.Holds ⟨-93,0,0,-36,25,8,10,11,65645232⟩ v :=
  deriveRows (r3007.omitted v hc h sound3007 rfl)
def r3026 : Round := ⟨⟨117,29,79,0,26,27,8,26,21⟩,false,150,91,16,19,18783,3105,203030,2900,183135,33650,2296212,⟨881189,1153412,2214023,2266051,1681672,2367039⟩⟩
theorem sound3026 : r3026.Sound := confirm (p := r3026)
theorem miss3026 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨765938,0,-272223,-204089,-302888,432100,18378,-54971,54511508999⟩ v ∨
    Row.Holds ⟨91,0,0,27,-6,-1,-1,-19,-1245556⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,6385540⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,6,0,1,19,65910249⟩ v :=
  deriveRows (r3026.omitted v hc h sound3026 rfl)
def r3031 : Round := ⟨⟨121,29,82,0,24,27,12,24,24⟩,false,150,95,13,7,12411,3225,217370,3016,196533,34366,2432294,⟨936344,1221530,2241686,2363053,1907504,2575476⟩⟩
theorem sound3031 : r3031.Sound := confirm (p := r3031)
theorem miss3031 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨832476,0,-285186,-213641,-315521,449384,18269,-59941,57329377029⟩ v ∨
    Row.Holds ⟨95,0,0,27,-3,-1,-3,-15,-1234344⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-392,0,1389808⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,3,0,3,15,65374753⟩ v :=
  deriveRows (r3031.omitted v hc h sound3031 rfl)
def r3034 : Round := ⟨⟨117,29,79,0,23,27,9,23,27⟩,false,152,91,15,16,15168,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2139479,2294517,1737616,2598635⟩⟩
theorem sound3034 : r3034.Sound := confirm (p := r3034)
theorem miss3034 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-304118,437900,18798,-56179,55261156311⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-4,-18,-1245403⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-432,0,4125152⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,4,18,65910096⟩ v :=
  deriveRows (r3034.omitted v hc h sound3034 rfl)
def r3048 : Round := ⟨⟨121,29,82,0,30,26,15,30,11⟩,false,147,95,14,11,17941,3225,217370,3016,196533,33739,2386076,⟨919001,1198445,2406610,2283393,1977489,2096510⟩⟩
theorem sound3048 : r3048.Sound := confirm (p := r3048)
theorem miss3048 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨819129,0,-279444,-207734,-319202,440336,11739,-65225,56147574492⟩ v ∨
    Row.Holds ⟨95,0,0,26,-15,-1,4,-11,-1234575⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-510,0,3229020⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,15,0,-4,11,65374984⟩ v :=
  deriveRows (r3048.omitted v hc h sound3048 rfl)
def r3062 : Round := ⟨⟨118,28,80,0,25,26,15,25,15⟩,false,152,93,18,27,20180,3045,199955,2842,180264,33698,2334228,⟨896674,1169380,2197694,2249538,1942273,2185775⟩⟩
theorem sound3062 : r3062.Sound := confirm (p := r3062)
theorem miss3062 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799686,0,-272706,-204010,-306915,429142,18146,-63413,54806088362⟩ v ∨
    Row.Holds ⟨93,0,0,26,-11,-1,-1,-11,-1198481⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-551,0,10734696⟩ v ∨
    Row.Holds ⟨-93,0,0,-26,11,0,1,11,65732103⟩ v :=
  deriveRows (r3062.omitted v hc h sound3062 rfl)
def r3066 : Round := ⟨⟨117,28,80,0,26,24,12,26,24⟩,false,152,92,17,24,21782,3016,196533,2814,177072,33518,2300576,⟨896674,1169380,2230306,2178710,1835552,2481689⟩⟩
theorem sound3066 : r3066.Sound := confirm (p := r3066)
theorem miss3066 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783080,0,-272706,-204898,-302979,424914,15440,-59058,55024395828⟩ v ∨
    Row.Holds ⟨92,0,0,24,0,-1,2,-12,-1067333⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-540,0,9801000⟩ v ∨
    Row.Holds ⟨-92,0,0,-24,0,0,-2,12,65732026⟩ v :=
  deriveRows (r3066.omitted v hc h sound3066 rfl)
def r3070 : Round := ⟨⟨104,25,71,0,27,22,9,27,15⟩,false,178,81,24,52,20566,2405,139360,2225,123950,34265,2081313,⟨815493,1067718,2163432,2012319,1619400,2056322⟩⟩
theorem sound3070 : r3070.Sound := confirm (p := r3070)
theorem miss3070 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨694152,0,-252225,-190771,-283858,393825,20212,-52526,50781037343⟩ v ∨
    Row.Holds ⟨81,0,0,22,-7,-1,5,-13,-969663⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-775,0,27247300⟩ v ∨
    Row.Holds ⟨-81,0,0,-22,7,0,-5,13,67338279⟩ v :=
  deriveRows (r3070.omitted v hc h sound3070 rfl)
def r5000 : Round := ⟨⟨121,29,87,0,23,10,5,23,5⟩,true,147,95,25,63,17941,3225,217370,3016,196533,33739,2386076,⟨1012796,1313410,2316994,1904129,1773963,2063641⟩⟩
theorem sound5000 : r5000.Sound := confirm (p := r5000)
theorem miss5000 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨819129,0,-300614,-253329,-328207,440336,25742,-38529,61605740811⟩ v ∨
    Row.Holds ⟨95,0,0,10,-5,-1,13,-5,-344034⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-702,0,29850496⟩ v ∨
    Row.Holds ⟨-95,0,0,-10,5,0,-13,5,64484443⟩ v :=
  deriveRows (r5000.omitted v hc h sound5000 rfl)
def r6000 : Round := ⟨⟨78,17,56,1,23,14,6,23,14⟩,false,158,138,2,8,142827,1269,54642,1139,46495,21679,3135699,⟨397524,500325,1054341,887784,756767,972129⟩⟩
theorem sound6000 : r6000.Sound := confirm (p := r6000)
theorem miss6000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨-143997,0,-102801,-62274,-106024,157144,6875,-20736,19898384791⟩ v ∨
    Row.Holds ⟨138,0,0,15,-1,-2,8,-7,-759724⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-81,0,3856275⟩ v ∨
    Row.Holds ⟨-138,0,0,-15,1,1,-8,7,70536186⟩ v :=
  deriveRows (r6000.omitted v hc h sound6000 rfl)
def r6012 : Round := ⟨⟨124,30,84,0,24,27,14,24,20⟩,false,140,120,8,6,19923,3410,235755,3195,213740,33295,3210780,⟨927575,1209050,2202772,2317142,1947043,2398740⟩⟩
theorem sound6012 : r6012.Sound := confirm (p := r6012)
theorem miss6012 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784620,0,-281475,-209127,-314663,444105,14485,-62736,56518965320⟩ v ∨
    Row.Holds ⟨120,0,0,27,-7,-1,-3,-13,-1270672⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-252,0,1255023⟩ v ∨
    Row.Holds ⟨-120,0,0,-27,7,0,3,13,65017868⟩ v :=
  deriveRows (r6012.omitted v hc h sound6012 rfl)
def r6016 : Round := ⟨⟨124,30,84,0,24,27,14,24,20⟩,false,140,120,9,7,19923,3410,235755,3195,213740,33295,3210780,⟨927575,1209050,2202772,2317142,1947043,2398740⟩⟩
theorem sound6016 : r6016.Sound := confirm (p := r6016)
theorem miss6016 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784620,0,-281475,-209127,-314663,444105,14485,-62736,56517267275⟩ v ∨
    Row.Holds ⟨120,0,0,27,-7,-1,-3,-13,-1270723⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-280,0,1593680⟩ v ∨
    Row.Holds ⟨-120,0,0,-27,7,0,3,13,65017919⟩ v :=
  deriveRows (r6016.omitted v hc h sound6016 rfl)
def r6019 : Round := ⟨⟨124,30,84,0,24,27,14,24,20⟩,false,140,120,9,8,19923,3410,235755,3195,213740,33295,3210780,⟨927575,1209050,2202772,2317142,1947043,2398740⟩⟩
theorem sound6019 : r6019.Sound := confirm (p := r6019)
theorem miss6019 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784620,0,-281475,-209127,-314663,444105,14485,-62736,56516468195⟩ v ∨
    Row.Holds ⟨120,0,0,27,-7,-1,-3,-13,-1270747⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-280,0,1792890⟩ v ∨
    Row.Holds ⟨-120,0,0,-27,7,0,3,13,65017943⟩ v :=
  deriveRows (r6019.omitted v hc h sound6019 rfl)
def r6023 : Round := ⟨⟨121,29,82,0,30,26,15,30,11⟩,false,144,95,6,2,23471,3225,217370,3016,196533,33112,2339858,⟨901658,1175360,2361475,2239557,1939137,2055470⟩⟩
theorem sound6023 : r6023.Sound := confirm (p := r6023)
theorem miss6023 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨805782,0,-273702,-203285,-312593,431288,10530,-63812,54990597621⟩ v ∨
    Row.Holds ⟨95,0,0,26,-15,-1,4,-11,-1234065⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-238,0,492849⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,15,0,-4,11,65374474⟩ v :=
  deriveRows (r6023.omitted v hc h sound6023 rfl)
def r6028 : Round := ⟨⟨123,31,83,0,6,29,13,6,0⟩,false,137,96,5,1,20726,3472,239072,3255,216845,32984,2375856,⟨904824,1183080,1620728,2348179,1879969,1726944⟩⟩
theorem sound6028 : r6028.Sound := confirm (p := r6028)
theorem miss6028 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨790608,0,-278256,-208563,-335301,442680,-31181,-59534,55643006792⟩ v ∨
    Row.Holds ⟨96,0,0,29,-29,-1,-23,-16,-1317755⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-60,0,248688⟩ v ∨
    Row.Holds ⟨-96,0,0,-29,29,0,23,16,65196022⟩ v :=
  deriveRows (r6028.omitted v hc h sound6028 rfl)
def r6033 : Round := ⟨⟨119,29,104,8,26,28,9,26,11⟩,false,151,93,15,21,13772,3165,210140,2958,189776,34215,2378880,⟨1057955,1183355,2019741,2349488,1989056,1572080⟩⟩
theorem sound6033 : r6033.Sound := confirm (p := r6033)
theorem miss6033 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803115,0,-125400,65607,-77967,169980,-12403,-15933,18510109450⟩ v ∨
    Row.Holds ⟨93,0,0,36,-25,-9,-10,-11,-1243055⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-480,0,4847040⟩ v ∨
    Row.Holds ⟨-93,0,0,-36,25,8,10,11,65645606⟩ v :=
  deriveRows (r6033.omitted v hc h sound6033 rfl)
def r6040 : Round := ⟨⟨108,26,78,2,27,27,11,27,31⟩,false,161,122,7,14,34279,2592,155997,2405,139360,32512,3408181,⟨806992,1011085,1986840,2068488,1652890,2328818⟩⟩
theorem sound6040 : r6040.Sound := confirm (p := r6040)
theorem miss6040 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨558283,0,-204093,-114555,-195306,319776,16624,-39570,39054938557⟩ v ∨
    Row.Holds ⟨122,0,0,29,2,-3,-2,-14,-1292517⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-248,0,4113240⟩ v ∨
    Row.Holds ⟨-122,0,0,-29,-2,2,2,14,67136849⟩ v :=
  deriveRows (r6040.omitted v hc h sound6040 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end

end Twice
