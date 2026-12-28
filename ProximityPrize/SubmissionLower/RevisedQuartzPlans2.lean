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

def r2 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,53,53,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,56112469093⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-971610⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-1566,0,122696532⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67340226⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r5 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,170,75,25,34,16189,3375,235970,3161,213933,39541,2008044,⟨1203024,1560797,2809707,2670747,2344446,3224887⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957531,0,-357773,-279589,-395976,534209,19204,-69109,73201105348⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-643805⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-754,0,14730170⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128859⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r8 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,162,75,25,34,31292,3375,235970,3161,213933,37829,1917036,⟨1150336,1491173,2685955,2551491,2239038,3079575⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨920139,0,-340837,-265909,-376768,508921,16852,-65837,69690754252⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-643805⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-754,0,28473900⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128859⟩ v :=
  deriveRows (r8.omitted v hc h sound8 rfl)
def r11 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,212,36,109,109,28256,2275,129025,2100,114400,39200,856008,⟨1103608,1210956,2137520,2133306,2155460,2184172⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555192,0,-107348,96850,-11666,129500,-4214,-22154,14144917348⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-804955⟩ v ∨
    Row.Holds ⟨0,0,0,-220,0,0,-3300,0,341873400⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67435713⟩ v :=
  deriveRows (r11.omitted v hc h sound11 rfl)
def r14 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,13,3,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62909867299⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333445⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,3741360⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949570⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r17 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,27,31,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14482624334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-800686⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-840,0,22555008⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67431444⟩ v :=
  deriveRows (r17.omitted v hc h sound17 rfl)
def r20 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,134,134,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,55961590393⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-975660⟩ v ∨
    Row.Holds ⟨0,0,0,-270,0,0,-3915,0,766853325⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67344276⟩ v :=
  deriveRows (r20.omitted v hc h sound20 rfl)
def r23 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,188,15,28,20,9088,2987,193140,2786,173908,40574,308664,⟨1071844,1404330,2523861,2628528,2130690,2800562⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨299946,0,-332486,-250422,-374904,520982,23519,-70198,67076461884⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,5533374⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r26 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,9,4,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound26 : r26.Sound := confirm (p := r26)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66099157408⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199261⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-350,0,791150⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65732883⟩ v :=
  deriveRows (r26.omitted v hc h sound26 rfl)
def r29 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,181,75,23,11,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2636253,2703089,2088240,2837310⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,26621,-68806,67216671775⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-1,-17,-1199731⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-696,0,2987712⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,1,17,65733353⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r32 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,180,83,21,17,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2901084⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24922,-78258,66830321737⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-704,0,4827240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65733544⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r35 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,7,1,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound35 : r35.Sound := confirm (p := r35)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17339093473⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102392⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-256,0,253168⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636014⟩ v :=
  deriveRows (r35.omitted v hc h sound35 rfl)
def r38 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,3,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17077298295⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102448⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-256,0,622624⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636070⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r41 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17072674465⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102566⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-288,0,1225791⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636188⟩ v :=
  deriveRows (r41.omitted v hc h sound41 rfl)
def r44 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,180,94,19,17,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2502504,2647452,2344703,2312489⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-25118,164210,-15088,-17323,17563086281⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1103282⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-680,0,4388400⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636904⟩ v :=
  deriveRows (r44.omitted v hc h sound44 rfl)
def r47 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,173,75,5,5,24908,3135,206570,2929,186441,38567,2042172,⟨1027275,1346507,2565021,2589369,2039046,2868487⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨850353,0,-319232,-240120,-356252,503788,24348,-66749,64210646794⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199118⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-180,0,896616⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65732740⟩ v :=
  deriveRows (r47.omitted v hc h sound47 rfl)
def r50 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,174,83,7,7,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2603584,2010561,2731498⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-241563,-360552,506717,24486,-66118,64585720410⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199215⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-232,0,1477760⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732837⟩ v :=
  deriveRows (r50.omitted v hc h sound50 rfl)
def r53 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,180,83,19,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2822194⟩⟩
theorem sound53 : r53.Sound := confirm (p := r53)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24316,-78258,66840404005⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1199670⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-660,0,2438000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65733292⟩ v :=
  deriveRows (r53.omitted v hc h sound53 rfl)
def r56 : Round := ⟨⟨118,29,80,0,25,25,14,25,20⟩,false,174,83,11,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2563428,2212465,2731498⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23103,-75540,64584053171⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,0,-11,-1199258⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-348,0,1662480⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,0,11,65732880⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
def r59 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,180,94,23,19,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2462545,2647452,2344703,2084552⟩⟩
theorem sound59 : r59.Sound := confirm (p := r59)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-37235,164210,-15138,-17323,17556004688⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1103459⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-792,0,5851200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65637081⟩ v :=
  deriveRows (r59.omitted v hc h sound59 rfl)
def r62 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,9,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound62 : r62.Sound := confirm (p := r62)
theorem miss62 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64578624951⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-310,0,2770800⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733020⟩ v :=
  deriveRows (r62.omitted v hc h sound62 rfl)
def r65 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,180,83,24,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2159569,2822194⟩⟩
theorem sound65 : r65.Sound := confirm (p := r65)
theorem miss65 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-72243,66826440864⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1200019⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-775,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733641⟩ v :=
  deriveRows (r65.omitted v hc h sound65 rfl)
def r68 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,174,83,11,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2090389,2731498⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-69783,64576531209⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3324960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733074⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
def r71 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,13,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound71 : r71.Sound := confirm (p := r71)
theorem miss71 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64195682798⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,4184208⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733128⟩ v :=
  deriveRows (r71.omitted v hc h sound71 rfl)
def r74 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,173,83,17,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1960261,2716382⟩⟩
theorem sound74 : r74.Sound := confirm (p := r74)
theorem miss74 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66476,64191517562⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-558,0,5379696⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65733236⟩ v :=
  deriveRows (r74.omitted v hc h sound74 rfl)
def r77 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,173,83,25,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1921462,2716382⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66244,64183187090⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1199830⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-806,0,7770672⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65733452⟩ v :=
  deriveRows (r77.omitted v hc h sound77 rfl)
def r80 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,175,75,13,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1943088,2691975⟩⟩
theorem sound80 : r80.Sound := confirm (p := r80)
theorem miss80 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64321,63251078785⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199534⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-420,0,5587960⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733156⟩ v :=
  deriveRows (r80.omitted v hc h sound80 rfl)
def r83 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,11,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound83 : r83.Sound := confirm (p := r83)
theorem miss83 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63983703491⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199658⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-348,0,6581520⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733280⟩ v :=
  deriveRows (r83.omitted v hc h sound83 rfl)
def r86 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,15,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63979826191⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199758⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-464,0,8775360⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733380⟩ v :=
  deriveRows (r86.omitted v hc h sound86 rfl)
def r89 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,179,94,17,7,14009,3135,206570,2929,186441,39803,2838660,⟨1262298,1391003,2410237,2633448,2291001,2073314⟩⟩
theorem sound89 : r89.Sound := confirm (p := r89)
theorem miss89 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨902822,0,-128705,110857,-36911,163135,-15607,-15780,17448673958⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102900⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-576,0,2017008⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636522⟩ v :=
  deriveRows (r89.omitted v hc h sound89 rfl)
def r92 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,14,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound92 : r92.Sound := confirm (p := r92)
theorem miss92 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66839283753⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199698⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-510,0,2742750⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733320⟩ v :=
  deriveRows (r92.omitted v hc h sound92 rfl)
def r95 : Round := ⟨⟨118,29,107,9,29,25,7,29,25⟩,false,174,94,7,9,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2385793,2563428,2229651,2237843⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-23372,157760,-16230,-15180,16810857728⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-5,-9,-1102625⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-264,0,1847200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,5,9,65636247⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r98 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,180,83,14,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2865533,2647452,2285611,2822194⟩⟩
theorem sound98 : r98.Sound := confirm (p := r98)
theorem miss98 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,21973,-78258,66838163501⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-525,0,2742750⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65733348⟩ v :=
  deriveRows (r98.omitted v hc h sound98 rfl)
def r101 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,180,83,19,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2036442,2822194⟩⟩
theorem sound101 : r101.Sound := confirm (p := r101)
theorem miss101 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-67730,66834122592⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199827⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,4876000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733449⟩ v :=
  deriveRows (r101.omitted v hc h sound101 rfl)
def r104 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,13,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound104 : r104.Sound := confirm (p := r104)
theorem miss104 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64195682798⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,4184208⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733128⟩ v :=
  deriveRows (r104.omitted v hc h sound104 rfl)
def r107 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,175,75,19,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1904624,2691975⟩⟩
theorem sound107 : r107.Sound := confirm (p := r107)
theorem miss107 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64224,63245093533⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1199690⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-600,0,7982800⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65733312⟩ v :=
  deriveRows (r107.omitted v hc h sound107 rfl)
def r110 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,176,94,19,19,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2254191,2039600⟩⟩
theorem sound110 : r110.Sound := confirm (p := r110)
theorem miss110 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-35939,159910,-16084,-15420,17043755935⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1103304⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,7782800⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636926⟩ v :=
  deriveRows (r110.omitted v hc h sound110 rfl)
def r113 : Round := ⟨⟨118,28,107,9,29,25,7,29,13⟩,false,177,94,9,44,24932,3045,199955,2842,180264,38773,2738685,⟨1231197,1351530,2379096,2558522,2223088,1795978⟩⟩
theorem sound113 : r113.Sound := confirm (p := r113)
theorem miss113 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨905977,0,-120333,111290,-51689,151235,-14439,-13523,15924503529⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-9,-1103708⟩ v ∨
    Row.Holds ⟨0,0,0,-90,0,0,-330,0,11218500⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,9,65637330⟩ v :=
  deriveRows (r113.omitted v hc h sound113 rfl)
def r116 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,276,64,53,143,56643,1273,53181,1143,45192,37023,1849020,⟨596430,787005,1850782,1590278,1227131,1803739⟩⟩
theorem sound116 : r116.Sound := confirm (p := r116)
theorem miss116 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨520452,0,-190575,-136859,-213461,314325,35680,-44106,36863821784⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,440440416⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r116.omitted v hc h sound116 rfl)
def r119 : Round := ⟨⟨118,29,80,0,25,26,12,25,24⟩,false,180,75,14,4,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2622549,2688874,2201294,2980067⟩⟩
theorem sound119 : r119.Sound := confirm (p := r119)
theorem miss119 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26316,-72546,66854327137⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1199322⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-435,0,914250⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732944⟩ v :=
  deriveRows (r119.omitted v hc h sound119 rfl)
def r122 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,180,83,23,15,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2901084⟩⟩
theorem sound122 : r122.Sound := confirm (p := r122)
theorem miss122 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24316,-78258,66828801395⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1199960⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-792,0,4680960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65733582⟩ v :=
  deriveRows (r122.omitted v hc h sound122 rfl)
def r125 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,172,127,23,25,5133,3472,243536,3255,221030,40579,4217116,⟨1188566,1550231,2661048,2882516,2304556,3243654⟩⟩
theorem sound125 : r125.Sound := confirm (p := r125)
theorem miss125 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨936417,0,-361665,-277231,-401717,556605,18573,-71304,73467264009⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-1000141⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-600,0,3201744⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64485195⟩ v :=
  deriveRows (r125.omitted v hc h sound125 rfl)
def r128 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,80187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound128 : r128.Sound := confirm (p := r128)
theorem miss128 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53149684559⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3848880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r128.omitted v hc h sound128 rfl)
def r131 : Round := ⟨⟨117,28,80,0,24,25,9,24,23⟩,false,185,76,14,18,12509,3016,196533,2814,177072,40184,2158534,⟨1077514,1409818,2600714,2667050,2090778,2957328⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895450,0,-332304,-252632,-370646,517776,26152,-66672,67189482813⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,-1,-16,-1068569⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-420,0,3564495⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,1,16,65733262⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r134 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,172,65,9,19,26725,3135,206570,2929,186441,38361,1690731,⟨1021715,1339091,2475108,2615126,2147504,2890424⟩⟩
theorem sound134 : r134.Sound := confirm (p := r134)
theorem miss134 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802734,0,-317376,-240288,-352020,500859,24935,-69432,63814971718⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,5344600⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r134.omitted v hc h sound134 rfl)
def r137 : Round := ⟨⟨118,29,107,9,31,25,8,31,31⟩,false,174,94,12,10,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2463954,2563428,2269781,2464825⟩⟩
theorem sound137 : r137.Sound := confirm (p := r137)
theorem miss137 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-17716,157760,-16845,-16537,16802366441⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-3,-8,-1102844⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-455,0,3301870⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,3,8,65636466⟩ v :=
  deriveRows (r137.omitted v hc h sound137 rfl)
def r140 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,169,75,5,7,41005,3016,196533,2814,177072,36952,1944426,⟨989834,1293242,2316022,2485544,1916666,2528575⟩⟩
theorem sound140 : r140.Sound := confirm (p := r140)
theorem miss140 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826974,0,-303408,-231550,-338647,472752,21714,-59306,61289574493⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1968144⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r140.omitted v hc h sound140 rfl)
def r143 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,191,17,26,26,42079,2484,144495,2301,128700,37254,339481,⟨886672,1165782,2283837,2235528,1733702,2252092⟩⟩
theorem sound143 : r143.Sound := confirm (p := r143)
theorem miss143 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨293837,0,-279110,-212904,-314596,437190,26199,-56984,56162761993⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,30674133⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r143.omitted v hc h sound143 rfl)
def r146 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,168,65,5,7,33991,3135,206570,2929,186441,37537,1652687,⟨999475,1309427,2458101,2557418,2060306,2825840⟩⟩
theorem sound146 : r146.Sound := confirm (p := r146)
theorem miss146 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨787218,0,-309952,-234492,-343496,489143,24243,-65943,62314596959⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199168⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-174,0,1631472⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65732790⟩ v :=
  deriveRows (r146.omitted v hc h sound146 rfl)
def r149 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,171,65,7,7,28542,3135,206570,2929,186441,38155,1681220,⟨1016155,1331675,2499213,2600699,2095553,2874278⟩⟩
theorem sound149 : r149.Sound := confirm (p := r149)
theorem miss149 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798855,0,-315520,-238839,-349889,497930,25176,-67179,63449009480⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199222⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-232,0,1826560⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65732844⟩ v :=
  deriveRows (r149.omitted v hc h sound149 rfl)
def r152 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,14,19,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound152 : r152.Sound := confirm (p := r152)
theorem miss152 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17050417385⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103134⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,5837100⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636756⟩ v :=
  deriveRows (r152.omitted v hc h sound152 rfl)
def r155 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,173,94,13,7,24908,3135,206570,2929,186441,38567,2747490,⟨1222782,1346507,2334583,2549424,2217381,2005886⟩⟩
theorem sound155 : r155.Sound := confirm (p := r155)
theorem miss155 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨877808,0,-123725,108361,-34967,156685,-16561,-15060,16675744504⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102764⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,2789472⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636386⟩ v :=
  deriveRows (r155.omitted v hc h sound155 rfl)
def r158 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,19,24,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound158 : r158.Sound := confirm (p := r158)
theorem miss158 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66829121467⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199952⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-580,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733574⟩ v :=
  deriveRows (r158.omitted v hc h sound158 rfl)
def r161 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,174,65,14,19,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2050359,2922716⟩⟩
theorem sound161 : r161.Sound := confirm (p := r161)
theorem miss161 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-65520,64566489002⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,6927000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65733333⟩ v :=
  deriveRows (r161.omitted v hc h sound161 rfl)
def r164 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,24,29,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound164 : r164.Sound := confirm (p := r164)
theorem miss164 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64544078208⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,17317500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733911⟩ v :=
  deriveRows (r164.omitted v hc h sound164 rfl)
def r167 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,24,29,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound167 : r167.Sound := confirm (p := r167)
theorem miss167 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64165484837⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,18679500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733911⟩ v :=
  deriveRows (r167.omitted v hc h sound167 rfl)
def r170 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,178,15,28,20,26809,2987,193140,2786,173908,38564,292344,⟨1018124,1332830,2396671,2494968,2021490,2656602⟩⟩
theorem sound170 : r170.Sound := confirm (p := r170)
theorem miss170 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨286116,0,-314706,-236602,-354454,493122,21169,-66418,63442851404⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,16325463⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r170.omitted v hc h sound170 rfl)
def r173 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,39,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound173 : r173.Sound := confirm (p := r173)
theorem miss173 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66420924848⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200694⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1240,0,16808400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734316⟩ v :=
  deriveRows (r173.omitted v hc h sound173 rfl)
def r176 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,179,83,34,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2066046,2807078⟩⟩
theorem sound176 : r176.Sound := confirm (p := r176)
theorem miss176 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-69446,66426298253⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1200559⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1085,0,14707350⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65734181⟩ v :=
  deriveRows (r176.omitted v hc h sound176 rfl)
def r179 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,176,94,27,33,26722,3045,199955,2842,180264,38570,2723860,⟨1224700,1344244,2366538,2544764,2251020,1786114⟩⟩
theorem sound179 : r179.Sound := confirm (p := r179)
theorem miss179 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨901720,0,-119544,110860,-51320,150220,-14624,-14816,15791634010⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1104001⟩ v ∨
    Row.Holds ⟨0,0,0,-68,0,0,-924,0,25437440⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65637623⟩ v :=
  deriveRows (r179.omitted v hc h sound179 rfl)
def r182 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,195,10,62,41,23830,2646,161910,2457,144846,39312,183651,⟨988026,1293188,2401451,2387635,1940296,2651995⟩⟩
theorem sound182 : r182.Sound := confirm (p := r182)
theorem miss182 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨209469,0,-305162,-229583,-342984,476658,25496,-63717,61513153454⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,63048888⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r182.omitted v hc h sound182 rfl)
def r185 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,169,75,15,28,10876,3472,243536,3255,221030,39928,2048910,⟨1213625,1579025,2964858,2703407,2459157,3307767⟩⟩
theorem sound185 : r185.Sound := confirm (p := r185)
theorem miss185 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨945690,0,-365400,-285894,-404720,546840,18045,-75174,74766682272⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-643534⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,5045536⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64128588⟩ v :=
  deriveRows (r185.omitted v hc h sound185 rfl)
def r188 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,3,7,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,5264,-56701,52564205072⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,3097504⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r191 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,177,75,19,9,17642,3135,206570,2929,186441,39391,2087676,⟨1049515,1376171,2659964,2646229,2124979,2932247⟩⟩
theorem sound191 : r191.Sound := confirm (p := r191)
theorem miss191 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866649,0,-326656,-245892,-364800,515504,25656,-69615,65706447246⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-620,0,3528000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65733236⟩ v :=
  deriveRows (r191.omitted v hc h sound191 rfl)
def r194 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,14,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66849326012⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199447⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,1828500⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733069⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r197 : Round := ⟨⟨118,29,80,0,27,25,14,27,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2822194⟩⟩
theorem sound197 : r197.Sound := confirm (p := r197)
theorem miss197 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-78258,66831842079⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-11,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-775,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,11,65733506⟩ v :=
  deriveRows (r197.omitted v hc h sound197 rfl)
def r200 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,9,9,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound200 : r200.Sound := confirm (p := r200)
theorem miss200 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66854527182⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199317⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-290,0,1219000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732939⟩ v :=
  deriveRows (r200.omitted v hc h sound200 rfl)
def r203 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,187,75,11,15,8947,3016,196533,2814,177072,40588,2143902,⟨1088474,1424390,2548312,2736788,2112542,2787865⟩⟩
theorem sound203 : r203.Sound := confirm (p := r203)
theorem miss203 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨900198,0,-335916,-257110,-375781,523404,26124,-65750,67936009223⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068403⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-312,0,1717440⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65733096⟩ v :=
  deriveRows (r203.omitted v hc h sound203 rfl)
def r206 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,162,76,3,1,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1913702,2602783⟩⟩
theorem sound206 : r206.Sound := confirm (p := r206)
theorem miss206 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨801564,0,-290766,-220110,-323059,453054,19903,-60434,58706148506⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1067887⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-116,0,427760⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732580⟩ v :=
  deriveRows (r206.omitted v hc h sound206 rfl)
def r209 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,39,19,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound209 : r209.Sound := confirm (p := r209)
theorem miss209 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66043919593⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1200656⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-1400,0,12658400⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65734278⟩ v :=
  deriveRows (r209.omitted v hc h sound209 rfl)
def r212 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,174,83,14,14,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2776577,2563428,2212465,2731498⟩⟩
theorem sound212 : r212.Sound := confirm (p := r212)
theorem miss212 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,19489,-75540,64565907407⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-525,0,5195250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65733348⟩ v :=
  deriveRows (r212.omitted v hc h sound212 rfl)
def r215 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,174,83,14,19,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2736394,2563428,2212465,2731498⟩⟩
theorem sound215 : r215.Sound := confirm (p := r215)
theorem miss215 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,20899,-75540,64561177101⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199848⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,6927000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733470⟩ v :=
  deriveRows (r215.omitted v hc h sound215 rfl)
def r218 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,179,75,29,29,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2648361,2674659,2106924,2964127⟩⟩
theorem sound218 : r218.Sound := confirm (p := r218)
theorem miss218 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26298,-69113,66433980232⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1200366⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-900,0,12606300⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733988⟩ v :=
  deriveRows (r218.omitted v hc h sound218 rfl)
def r221 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,177,75,11,15,26757,3016,196533,2814,177072,38568,2033082,⟨1033674,1351530,2419262,2597208,2003722,2643815⟩⟩
theorem sound221 : r221.Sound := confirm (p := r221)
theorem miss221 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨859518,0,-317856,-242910,-355151,495264,23674,-62170,64236729893⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068403⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-312,0,5136960⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65733096⟩ v :=
  deriveRows (r221.omitted v hc h sound221 rfl)
def r224 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,161,127,19,39,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2813281,2794657,2406422,3101876⟩⟩
theorem sound224 : r224.Sound := confirm (p := r224)
theorem miss224 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20144,-76981,70393326400⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-1000642⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-640,0,15319200⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64485696⟩ v :=
  deriveRows (r224.omitted v hc h sound224 rfl)
def r227 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,200,75,59,129,9470,2727,170982,2535,153270,40935,2165256,⟨1124281,1463178,2646845,2674494,2162366,3006775⟩⟩
theorem sound227 : r227.Sound := confirm (p := r227)
theorem miss227 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨904869,0,-338897,-269811,-373216,504465,27649,-60962,69227175286⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-547827⟩ v ∨
    Row.Holds ⟨0,0,0,-260,0,0,-1620,0,73850400⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65736804⟩ v :=
  deriveRows (r227.omitted v hc h sound227 rfl)
def r230 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,167,17,26,26,80765,2484,144495,2301,128700,32862,297121,⟨781024,1024878,2012445,1966032,1522838,1977340⟩⟩
theorem sound230 : r230.Sound := confirm (p := r230)
theorem miss230 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨261533,0,-243854,-185328,-274204,381966,19311,-49736,48983429761⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,58876227⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r230.omitted v hc h sound230 rfl)
def r233 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,174,83,29,39,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2696472,2563428,2212465,2731498⟩⟩
theorem sound233 : r233.Sound := confirm (p := r233)
theorem miss233 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22048,-75540,64523102015⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1200830⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-990,0,27708000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65734452⟩ v :=
  deriveRows (r233.omitted v hc h sound233 rfl)
def r236 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,83667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound236 : r236.Sound := confirm (p := r236)
theorem miss236 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,43938667954⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-313772⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,1386747375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69303808⟩ v :=
  deriveRows (r236.omitted v hc h sound236 rfl)
def r239 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,292,65,55,114,38400,1273,53181,1143,45192,39103,1995402,⟨874590,857610,1911337,1840767,1630012,1751174⟩⟩
theorem sound239 : r239.Sound := confirm (p := r239)
theorem miss239 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨546293,0,16980,229036,167799,-58417,7636,15240,-13896078839⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-811222⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,247283120⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70980897⟩ v :=
  deriveRows (r239.omitted v hc h sound239 rfl)
def r242 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound242 : r242.Sound := confirm (p := r242)
theorem miss242 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62919670459⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333155⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,935340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949280⟩ v :=
  deriveRows (r242.omitted v hc h sound242 rfl)
def r245 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,173,10,62,41,60467,2646,161910,2457,144846,35154,162993,⟨882426,1152982,2144293,2129135,1728634,2362123⟩⟩
theorem sound245 : r245.Sound := confirm (p := r245)
theorem miss245 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨188547,0,-270556,-202765,-303296,422604,19996,-56501,54454288388⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,159990390⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r245.omitted v hc h sound245 rfl)
def r248 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,176,66,10,1000000,19459,3135,206570,2929,186441,39185,1762605,⟨1242540,1529750,2179333,2179333,2179333,2530602⟩⟩
theorem sound248 : r248.Sound := confirm (p := r248)
theorem miss248 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨823605,0,-287210,-179363,-272899,395020,0,0,56487925525⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-96690⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,214027214027⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64630312⟩ v :=
  deriveRows (r248.omitted v hc h sound248 rfl)
def r251 : Round := ⟨⟨124,30,104,5,0,1,1,20,21⟩,true,169,11,17,2000000,14418,3410,235755,3195,213740,39530,204654,⟨1328040,1579025,2444460,2479339,2484379,2716763⟩⟩
theorem sound251 : r251.Sound := confirm (p := r251)
theorem miss251 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨230176,0,-250985,-70184,-237424,339110,-4651,-5040,47161344025⟩ v ∨
    Row.Holds ⟨11,0,0,21,0,-6,-1,0,-326805⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-72,0,518976259488⟩ v ∨
    Row.Holds ⟨-11,0,0,-21,0,5,1,0,64074001⟩ v :=
  deriveRows (r251.omitted v hc h sound251 rfl)
def r254 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,169,74,3,35,25126,3255,221030,3045,199955,38535,1962330,⟨1241150,1525163,2689235,2439609,2318573,2510552⟩⟩
theorem sound254 : r254.Sound := confirm (p := r254)
theorem miss254 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨889260,0,-284013,-143746,-302153,395955,20119,-33104,55799033560⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,7,-4,-264752⟩ v ∨
    Row.Holds ⟨0,0,0,-72,0,0,-76,0,3617856⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64274090⟩ v :=
  deriveRows (r254.omitted v hc h sound254 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
