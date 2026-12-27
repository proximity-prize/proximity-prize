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

def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,211,64,53,143,81256,1273,53181,1143,45192,28573,1421320,⟨459475,605005,1431597,1223288,942561,1385399⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28103607222⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1095634⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,631831104⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71265309⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,170,129,31,71,83786,1771,88550,1617,77231,27797,3411525,⟨597401,759500,1579156,1394712,1177094,1208891⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨174288,0,-162099,-107069,-175540,245476,10135,-32555,31952999280⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-729731⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,193038336⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68933341⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,140,68,36,14,80804,2405,139360,2225,123950,27425,1311440,⟨681140,886165,1638050,1650149,1304029,1469750⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨553460,0,-205025,-160634,-230976,309275,12099,-37830,41628361665⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-611985⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,44845110⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66980601⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,133,29,23,48,83239,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1634505,1325128,1881513⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40422765104⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-874802⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,97886712⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66981276⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,145,75,15,24,59261,2639,164866,2450,147575,29855,1542900,⟨818325,1055925,1798081,1899309,1615789,2158829⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696225,0,-237600,-186574,-259520,352800,11663,-44885,48462770900⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-542769⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,23703600⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65731746⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,146,75,26,48,32468,3016,196533,2814,177072,32306,1689540,⟨863794,1125664,2019207,2164510,1666380,2197260⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52782015594⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1067999⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,42952518⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732692⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,126,75,36,267,61235,3161,213933,2954,193312,29036,1467900,⟨866404,1116654,1363404,2806298,1679337,2974924⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨709800,0,-250250,-295916,-168626,369250,49166,52629,51094265914⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-474809⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,607186428⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64484147⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,91,80,6976,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61097939938⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1048863⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,51970248⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64664988⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,76246,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46041901240⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-999282⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,101404520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64484336⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r95 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,149,11,11,1000000,9502,3315,228440,3103,206886,34691,174844,⟨1165883,1378034,2129633,2191072,2129633,2394332⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨206757,0,-212151,-49836,-203260,285789,-7943,-7943,39648117662⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-324714⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-48,0,114000114000⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64071910⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r133 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,13,42,20180,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12951170394⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1101753⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-462,0,12147156⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65635375⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r194 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,152,75,13,32,20180,3045,199955,2842,180264,33698,1756032,⟨896674,1169380,2197694,2249538,1835705,2483859⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771318,0,-272706,-204010,-301717,429142,18146,-57939,54806256852⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198476⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-406,0,9322236⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732098⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r1006 : Round := ⟨⟨102,24,94,8,29,22,9,29,30⟩,false,181,80,18,32,26518,2275,129025,2100,114400,33775,2020680,⟨950065,1039805,1942830,1969465,1814075,1972428⟩⟩
theorem sound1006 : r1006.Sound := confirm (p := r1006)
theorem miss1006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681320,0,-89740,83590,-2963,107800,-7140,-13485,11733321415⟩ v ∨
    Row.Holds ⟨80,0,0,30,0,-9,-1,-5,-798860⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-627,0,16625532⟩ v ∨
    Row.Holds ⟨-80,0,0,-30,0,8,1,5,67429618⟩ v :=
  deriveRows (r1006.omitted v hc h sound1006 rfl)
def r1015 : Round := ⟨⟨103,25,95,8,26,18,9,26,26⟩,false,179,80,11,14,20796,2379,136656,2200,121450,34241,2058260,⟨976218,1073474,1892287,1882679,1865744,1897697⟩⟩
theorem sound1015 : r1015.Sound := confirm (p := r1015)
theorem miss1015 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681020,0,-97256,81061,-15018,117672,-9608,-17306,13279389687⟩ v ∨
    Row.Holds ⟨80,0,0,26,0,-9,0,-1,-750750⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-360,0,3742920⟩ v ∨
    Row.Holds ⟨-80,0,0,-26,0,8,0,1,67250437⟩ v :=
  deriveRows (r1015.omitted v hc h sound1015 rfl)
def r3002 : Round := ⟨⟨118,28,80,0,27,25,11,27,21⟩,false,151,93,19,28,21969,3045,199955,2842,180264,33495,2319609,⟨891194,1162094,2252093,2200814,1789476,2369262⟩⟩
theorem sound3002 : r3002.Sound := confirm (p := r3002)
theorem miss3002 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795426,0,-270900,-201345,-302428,426300,15711,-57592,54432937954⟩ v ∨
    Row.Holds ⟨93,0,0,25,-4,-1,2,-14,-1198607⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-620,0,12740860⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,4,0,-2,14,65732229⟩ v :=
  deriveRows (r3002.omitted v hc h sound3002 rfl)
def r3006 : Round := ⟨⟨119,29,107,9,31,28,7,31,6⟩,false,150,93,15,11,15597,3165,210140,2958,189776,34008,2363895,⟨1071304,1175939,2149105,2334838,1935630,1353850⟩⟩
theorem sound3006 : r3006.Sound := confirm (p := r3006)
theorem miss3006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798849,0,-104635,99397,-73260,134670,-18315,-8888,13531605368⟩ v ∨
    Row.Holds ⟨93,0,0,37,-31,-10,-6,-12,-1232060⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-560,0,2994240⟩ v ∨
    Row.Holds ⟨-93,0,0,-37,31,9,6,12,65634611⟩ v :=
  deriveRows (r3006.omitted v hc h sound3006 rfl)
def r3014 : Round := ⟨⟨118,28,80,0,28,25,12,28,7⟩,false,152,93,17,24,20180,3045,199955,2842,180264,33698,2334228,⟨896674,1169380,2300466,2214572,1835705,1923490⟩⟩
theorem sound3014 : r3014.Sound := confirm (p := r3014)
theorem miss3014 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799686,0,-272706,-202742,-315482,429142,15200,-59207,54805919872⟩ v ∨
    Row.Holds ⟨93,0,0,25,-18,-1,3,-13,-1198486⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-576,0,9080100⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,18,0,-3,13,65732108⟩ v :=
  deriveRows (r3014.omitted v hc h sound3014 rfl)
def r3028 : Round := ⟨⟨116,27,81,1,28,26,11,28,27⟩,false,156,92,23,41,22953,2898,186732,2700,167931,33588,2297844,⟨885963,1131354,2218371,2199756,1779853,2457127⟩⟩
theorem sound3028 : r3028.Sound := confirm (p := r3028)
theorem miss3028 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792252,0,-245391,-161526,-257371,384912,14973,-50329,48315140627⟩ v ∨
    Row.Holds ⟨92,0,0,27,0,-2,1,-14,-1282909⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-768,0,23134608⟩ v ∨
    Row.Holds ⟨-92,0,0,-27,0,1,-1,14,66078673⟩ v :=
  deriveRows (r3028.omitted v hc h sound3028 rfl)
def r3033 : Round := ⟨⟨121,29,82,0,25,26,13,25,22⟩,false,149,95,15,14,14254,3225,217370,3016,196533,34157,2416888,⟨930563,1213835,2261844,2312617,1931041,2491846⟩⟩
theorem sound3033 : r3033.Sound := confirm (p := r3033)
theorem miss3033 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨828027,0,-283272,-210700,-315857,446368,16616,-62465,56930492056⟩ v ∨
    Row.Holds ⟨95,0,0,26,-4,-1,-1,-13,-1234565⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-464,0,3420480⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,4,0,1,13,65374974⟩ v :=
  deriveRows (r3033.omitted v hc h sound3033 rfl)
def r3046 : Round := ⟨⟨118,28,80,0,28,25,14,28,14⟩,false,153,93,16,19,18390,3045,199955,2842,180264,33901,2348847,⟨902154,1176666,2314475,2228330,1918408,2166380⟩⟩
theorem sound3046 : r3046.Sound := confirm (p := r3046)
theorem miss3046 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803946,0,-274512,-204139,-310961,431984,15558,-62989,55180544263⟩ v ∨
    Row.Holds ⟨93,0,0,25,-11,-1,3,-11,-1198318⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-544,0,6251920⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,11,0,-3,11,65731940⟩ v :=
  deriveRows (r3046.omitted v hc h sound3046 rfl)
def r3061 : Round := ⟨⟨118,28,80,0,26,26,14,26,26⟩,false,155,93,15,19,14810,3045,199955,2842,180264,34307,2378085,⟨913114,1191238,2272535,2291436,1942324,2598463⟩⟩
theorem sound3061 : r3061.Sound := confirm (p := r3061)
theorem miss3061 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨812466,0,-278124,-208216,-307027,437668,18901,-62572,55921763989⟩ v ∨
    Row.Holds ⟨93,0,0,26,0,-1,0,-12,-1198222⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,4738560⟩ v ∨
    Row.Holds ⟨-93,0,0,-26,0,0,0,12,65731844⟩ v :=
  deriveRows (r3061.omitted v hc h sound3061 rfl)
def r3065 : Round := ⟨⟨116,27,84,2,29,27,9,29,26⟩,false,159,92,19,48,17717,2898,186732,2700,167931,34182,2340000,⟨920610,1152018,2262405,2275642,1771238,2401247⟩⟩
theorem sound3065 : r3065.Sound := confirm (p := r3065)
theorem miss3065 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804744,0,-231408,-132346,-228151,358236,13237,-42508,44719983512⟩ v ∨
    Row.Holds ⟨92,0,0,29,-3,-3,0,-16,-1272255⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-660,0,17360700⟩ v ∨
    Row.Holds ⟨-92,0,0,-29,3,2,0,16,66068019⟩ v :=
  deriveRows (r3065.omitted v hc h sound3065 rfl)
def r3069 : Round := ⟨⟨126,30,86,0,26,27,12,26,27⟩,false,141,99,14,18,14982,3472,243536,3255,221030,33852,2484450,⟨970376,1262276,2346943,2395379,1947978,2716737⟩⟩
theorem sound3069 : r3069.Sound := confirm (p := r3069)
theorem miss3069 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866898,0,-291900,-219099,-321358,455700,14584,-60379,58867284904⟩ v ∨
    Row.Holds ⟨99,0,0,27,0,-1,-1,-15,-1176574⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-450,0,4269300⟩ v ∨
    Row.Holds ⟨-99,0,0,-27,0,0,1,15,64661628⟩ v :=
  deriveRows (r3069.omitted v hc h sound3069 rfl)
def r4006 : Round := ⟨⟨125,29,90,0,16,16,10,16,16⟩,false,146,99,24,25,13554,3345,232190,3132,210395,34230,2506200,⟨1064480,1375650,2167287,2173745,2021933,2516715⟩⟩
theorem sound4006 : r4006.Sound := confirm (p := r4006)
theorem miss4006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882570,0,-311170,-250415,-342970,454140,6458,-53568,63852568405⟩ v ∨
    Row.Holds ⟨99,0,0,16,0,-1,0,-6,-331989⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-500,0,8808800⟩ v ∨
    Row.Holds ⟨-99,0,0,-16,0,0,0,6,63948114⟩ v :=
  deriveRows (r4006.omitted v hc h sound4006 rfl)
def r5010 : Round := ⟨⟨118,29,94,3,10,10,4,22,22⟩,true,152,92,19,29,13557,3135,206570,2929,186441,34241,2359516,⟨1064423,1307501,2172192,2174585,2002996,2432611⟩⟩
theorem sound5010 : r5010.Sound := confirm (p := r5010)
theorem miss5010 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨790656,0,-243078,-113782,-258026,339556,2393,-33857,47592327287⟩ v ∨
    Row.Holds ⟨92,0,0,22,0,-4,0,-6,-273816⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-280,0,8133000⟩ v ∨
    Row.Holds ⟨-92,0,0,-22,0,3,0,6,64807438⟩ v :=
  deriveRows (r5010.omitted v hc h sound5010 rfl)
def r6009 : Round := ⟨⟨121,29,82,0,25,26,13,25,22⟩,false,149,95,12,9,14254,3225,217370,3016,196533,34157,2416888,⟨930563,1213835,2261844,2312617,1931041,2491846⟩⟩
theorem sound6009 : r6009.Sound := confirm (p := r6009)
theorem miss6009 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨828027,0,-283272,-210700,-315857,446368,16616,-62465,56937425927⟩ v ∨
    Row.Holds ⟨95,0,0,26,-4,-1,-1,-13,-1234362⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-377,0,1852760⟩ v ∨
    Row.Holds ⟨-95,0,0,-26,4,0,1,13,65374771⟩ v :=
  deriveRows (r6009.omitted v hc h sound6009 rfl)
def r6015 : Round := ⟨⟨121,29,82,0,26,26,13,26,33⟩,false,144,94,7,7,23471,3225,217370,3016,196533,33112,2306835,⟨901658,1175360,2224712,2239557,1869371,2771306⟩⟩
theorem sound6015 : r6015.Sound := confirm (p := r6015)
theorem miss6015 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨805693,0,-273702,-203285,-299965,431288,14845,-60270,54984869245⟩ v ∨
    Row.Holds ⟨94,0,0,26,7,-1,0,-13,-1234238⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-240,0,1502016⟩ v ∨
    Row.Holds ⟨-94,0,0,-26,-7,0,0,13,65374647⟩ v :=
  deriveRows (r6015.omitted v hc h sound6015 rfl)
def r6018 : Round := ⟨⟨116,27,84,2,29,27,9,29,26⟩,false,159,92,15,25,17717,2898,186732,2700,167931,34182,2340000,⟨920610,1152018,2262405,2275642,1771238,2401247⟩⟩
theorem sound6018 : r6018.Sound := confirm (p := r6018)
theorem miss6018 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804744,0,-231408,-132346,-228151,358236,13237,-42508,44746748018⟩ v ∨
    Row.Holds ⟨92,0,0,29,-3,-3,0,-16,-1271472⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-528,0,7369440⟩ v ∨
    Row.Holds ⟨-92,0,0,-29,3,2,0,16,66067236⟩ v :=
  deriveRows (r6018.omitted v hc h sound6018 rfl)
def r6021 : Round := ⟨⟨140,33,119,8,8,30,9,8,31⟩,false,122,73,8,3,13886,4233,329596,3993,301972,33273,1560653,⟨1196205,1352830,1661914,2577112,2165977,2426047⟩⟩
theorem sound6021 : r6021.Sound := confirm (p := r6021)
theorem miss6021 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨868276,0,-156625,40092,-81846,216969,-82992,-21414,25083658813⟩ v ∨
    Row.Holds ⟨73,0,0,38,-7,-9,-30,-13,-1319343⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-108,0,499824⟩ v ∨
    Row.Holds ⟨-73,0,0,-38,7,8,30,13,62969403⟩ v :=
  deriveRows (r6021.omitted v hc h sound6021 rfl)
def r6026 : Round := ⟨⟨121,29,82,0,23,27,9,23,28⟩,false,146,66,7,3,19784,3225,217370,3016,196533,33530,1471815,⟨913220,1190750,2152911,2303745,1755880,2642115⟩⟩
theorem sound6026 : r6026.Sound := confirm (p := r6026)
theorem miss6026 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨741165,0,-277530,-207685,-304840,437320,16714,-55675,55772548545⟩ v ∨
    Row.Holds ⟨66,0,0,27,1,-1,-4,-18,-1234090⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-216,0,633024⟩ v ∨
    Row.Holds ⟨-66,0,0,-27,-1,0,4,18,65374499⟩ v :=
  deriveRows (r6026.omitted v hc h sound6026 rfl)
def r6031 : Round := ⟨⟨119,29,107,9,31,28,7,31,6⟩,false,150,93,14,18,15597,3165,210140,2958,189776,34008,2363895,⟨1071304,1175939,2149105,2334838,1935630,1353850⟩⟩
theorem sound6031 : r6031.Sound := confirm (p := r6031)
theorem miss6031 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798849,0,-104635,99397,-73260,134670,-18315,-8888,13525483928⟩ v ∨
    Row.Holds ⟨93,0,0,37,-31,-10,-6,-12,-1232240⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-525,0,4444575⟩ v ∨
    Row.Holds ⟨-93,0,0,-37,31,9,6,12,65634791⟩ v :=
  deriveRows (r6031.omitted v hc h sound6031 rfl)
def r6038 : Round := ⟨⟨116,28,84,2,27,27,10,27,23⟩,false,153,100,12,20,21611,2987,193140,2786,173908,33539,2590914,⟨902154,1131675,2156427,2235771,1776989,2263739⟩⟩
theorem sound6038 : r6038.Sound := confirm (p := r6038)
theorem miss6038 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762986,0,-229521,-131465,-229202,356394,12266,-44303,44354241592⟩ v ∨
    Row.Holds ⟨100,0,0,29,-6,-3,-2,-15,-1271200⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-403,0,5899257⟩ v ∨
    Row.Holds ⟨-100,0,0,-29,6,2,2,15,66066964⟩ v :=
  deriveRows (r6038.omitted v hc h sound6038 rfl)
def r6042 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,133,29,3,7,83239,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1634505,1325128,1881513⟩⟩
theorem sound6042 : r6042.Sound := confirm (p := r6042)
theorem miss6042 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40463876054⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-873277⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-116,0,2663584⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66979751⟩ v :=
  deriveRows (r6042.omitted v hc h sound6042 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end

end Twice
