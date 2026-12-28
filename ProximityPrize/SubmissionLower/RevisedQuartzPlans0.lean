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

def r0 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,165,18,59,59,20270,3441,239630,3225,217370,38865,358065,⟨1208930,1570550,2586641,2637314,2274442,3769544⟩⟩
theorem sound0 : r0.Sound := confirm (p := r0)
theorem miss0 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨341505,0,-361620,-289464,-393795,528900,11808,-64643,74165046880⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-336337⟩ v ∨
    Row.Holds ⟨0,0,0,-120,0,0,-1380,0,72964800⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63952462⟩ v :=
  deriveRows (r0.omitted v hc h sound0 rfl)
def r3 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,173,29,15,28,74468,2457,144846,2275,129025,33761,559130,⟨830498,1084198,2068114,1986138,1667900,2368982⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨419939,0,-253700,-192959,-281561,391300,19307,-53133,51287572250⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,34552224⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r3.omitted v hc h sound3 rfl)
def r6 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,161,75,15,28,26192,3472,243536,3255,221030,38192,1955550,⟨1160225,1508225,2834210,2582071,2348077,3157975⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908850,0,-348000,-271814,-384944,520800,15205,-71542,71159116688⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-643534⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,12152160⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64128588⟩ v :=
  deriveRows (r6.omitted v hc h sound6 rfl)
def r9 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,157,75,73,45,33850,3472,243536,3255,221030,37324,1908870,⟨1112667,1447287,2548113,2451366,2299646,2935764⟩⟩
theorem sound9 : r9.Sound := confirm (p := r9)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890430,0,-334620,-257599,-372426,507780,15225,-72224,68110262752⟩ v ∨
    Row.Holds ⟨75,0,0,20,3,-1,3,-6,-823388⟩ v ∨
    Row.Holds ⟨0,0,0,-92,0,0,-1998,0,115218592⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64308442⟩ v :=
  deriveRows (r9.omitted v hc h sound9 rfl)
def r12 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,159,189,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14184417334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-808226⟩ v ∨
    Row.Holds ⟨0,0,0,-380,0,0,-4800,0,765259200⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67438984⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,106555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44197208273⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,77677137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r18 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,206,36,31,37,37501,2275,129025,2100,114400,38150,832140,⟨1073890,1177830,2080034,2074950,2096360,2086274⟩⟩
theorem sound18 : r18.Sound := confirm (p := r18)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨541260,0,-103940,94780,-11324,125300,-5084,-21410,13791256590⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-800946⟩ v ∨
    Row.Holds ⟨0,0,0,-76,0,0,-960,0,45598784⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67431704⟩ v :=
  deriveRows (r18.omitted v hc h sound18 rfl)
def r21 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,159,18,11,11,31703,3441,239630,3225,217370,37569,345159,⟨1168160,1516550,2498111,2546480,2195536,3639170⟩⟩
theorem sound21 : r21.Sound := confirm (p := r21)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨331083,0,-348390,-278550,-378879,509550,10800,-62315,71520587968⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,4564944⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r21.omitted v hc h sound21 rfl)
def r24 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,179,94,11,7,14009,3135,206570,2929,186441,39803,2838660,⟨1262298,1391003,2410237,2633448,2291001,2073314⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨902822,0,-128705,110857,-36911,163135,-15607,-15780,17456793770⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102696⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-384,0,1344672⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636318⟩ v :=
  deriveRows (r24.omitted v hc h sound24 rfl)
def r27 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,177,75,9,4,17642,3135,206570,2929,186441,39391,2087676,⟨1049515,1376171,2659964,2646229,2124979,2932247⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866649,0,-326656,-245892,-364800,515504,25656,-69615,65722400601⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1199209⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-310,0,882000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65732831⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r30 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,179,75,14,14,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2648361,2674659,2106924,2964127⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26298,-69113,66465026572⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199586⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,3151575⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733208⟩ v :=
  deriveRows (r30.omitted v hc h sound30 rfl)
def r33 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,180,83,25,17,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2901084⟩⟩
theorem sound33 : r33.Sound := confirm (p := r33)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,25278,-78258,66827521107⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199992⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-806,0,5704920⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733614⟩ v :=
  deriveRows (r33.omitted v hc h sound33 rfl)
def r36 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,182,94,13,7,8559,3135,206570,2929,186441,40421,2884245,⟨1282056,1413251,2448064,2675460,2411961,2693293⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨915329,0,-131195,112105,-17833,166360,-15130,-19448,17843258497⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102764⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,958384⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636386⟩ v :=
  deriveRows (r36.omitted v hc h sound36 rfl)
def r39 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17074006755⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102532⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-256,0,1089592⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636154⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r42 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound42 : r42.Sound := confirm (p := r42)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17071577285⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102594⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-288,0,1400904⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636216⟩ v :=
  deriveRows (r42.omitted v hc h sound42 rfl)
def r45 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,182,83,17,7,8559,3135,206570,2929,186441,40421,2446720,⟨1077315,1413251,2649957,2717304,2058208,2852426⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908223,0,-335936,-253107,-377648,530149,26926,-68482,67605727870⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199475⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-522,0,1232208⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733097⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r48 : Round := ⟨⟨118,29,80,0,24,26,11,24,20⟩,false,178,83,14,4,15825,3135,206570,2929,186441,39597,2394960,⟨1055075,1383587,2556222,2660444,2136509,2791962⟩⟩
theorem sound48 : r48.Sound := confirm (p := r48)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891591,0,-328512,-247335,-369100,518433,25028,-70020,66096900379⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-15,-1199318⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-420,0,1186725⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,15,65732940⟩ v :=
  deriveRows (r48.omitted v hc h sound48 rfl)
def r51 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,180,94,11,9,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2462545,2647452,2344703,2084552⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-37235,164210,-15138,-17323,17583930970⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1102761⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-396,0,1462800⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65636383⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r54 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17071342175⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102600⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-320,0,1361990⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636222⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r57 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2822194⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24316,-78258,66834602700⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1199815⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-495,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65733437⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r60 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2243256,2822194⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-75912,66831842079⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-775,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65733506⟩ v :=
  deriveRows (r60.omitted v hc h sound60 rfl)
def r63 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,180,83,21,21,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2285611,2901084⟩⟩
theorem sound63 : r63.Sound := confirm (p := r63)
theorem miss63 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,25278,-78258,66827521107⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199992⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-682,0,5899960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733614⟩ v :=
  deriveRows (r63.omitted v hc h sound63 rfl)
def r66 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,183,83,19,19,14193,3045,199955,2842,180264,39991,2396842,⟨1066554,1395246,2734745,2641070,2192918,2810527⟩⟩
theorem sound66 : r66.Sound := confirm (p := r66)
theorem miss66 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨922411,0,-328692,-246049,-369412,517244,26298,-71731,66185292509⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,5676400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65733544⟩ v :=
  deriveRows (r66.omitted v hc h sound66 rfl)
def r69 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,11,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound69 : r69.Sound := confirm (p := r69)
theorem miss69 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64197765416⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3586464⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733074⟩ v :=
  deriveRows (r69.omitted v hc h sound69 rfl)
def r72 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,178,83,19,29,15825,3135,206570,2929,186441,39597,2394960,⟨1055075,1383587,2674040,2619444,2136509,2791962⟩⟩
theorem sound72 : r72.Sound := confirm (p := r72)
theorem miss72 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891591,0,-328512,-245932,-370503,518433,24598,-71423,66063797287⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-620,0,9493800⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733776⟩ v :=
  deriveRows (r72.omitted v hc h sound72 rfl)
def r75 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,179,83,24,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2106924,2807078⟩⟩
theorem sound75 : r75.Sound := confirm (p := r75)
theorem miss75 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-70521,66437045063⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,10505250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733911⟩ v :=
  deriveRows (r75.omitted v hc h sound75 rfl)
def r78 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,179,83,29,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2066046,2807078⟩⟩
theorem sound78 : r78.Sound := confirm (p := r78)
theorem miss78 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-69446,66431671658⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1200424⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-930,0,12606300⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65734046⟩ v :=
  deriveRows (r78.omitted v hc h sound78 rfl)
def r81 : Round := ⟨⟨118,28,80,0,25,25,8,25,20⟩,false,177,75,9,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1964432,2721613⟩⟩
theorem sound81 : r81.Sound := confirm (p := r81)
theorem miss81 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-65051,63985642141⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-17,-1199608⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-290,0,5484600⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,17,65733230⟩ v :=
  deriveRows (r81.omitted v hc h sound81 rfl)
def r84 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,180,75,24,34,19562,3045,199955,2842,180264,39382,2066328,⟨1050114,1373388,2613560,2599796,1996448,2766070⟩⟩
theorem sound84 : r84.Sound := confirm (p := r84)
theorem miss84 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨887322,0,-323274,-241858,-363184,508718,25618,-66146,65061894356⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1200366⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-750,0,17115000⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733988⟩ v :=
  deriveRows (r84.omitted v hc h sound84 rfl)
def r87 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,204,87,6,42,26813,2431,142090,2250,126475,39174,2612262,⟨928099,1217374,2422761,2255124,1929462,2348622⟩⟩
theorem sound87 : r87.Sound := confirm (p := r87)
theorem miss87 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795876,0,-289275,-215096,-328542,456750,28233,-66078,58060408983⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1101279⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,8070111⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67338824⟩ v :=
  deriveRows (r87.omitted v hc h sound87 rfl)
def r90 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,179,83,24,14,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2648361,2633448,2273420,2807078⟩⟩
theorem sound90 : r90.Sound := confirm (p := r90)
theorem miss90 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24890,-77805,66454677792⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-750,0,5252625⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65733468⟩ v :=
  deriveRows (r90.omitted v hc h sound90 rfl)
def r93 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,5,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound93 : r93.Sound := confirm (p := r93)
theorem miss93 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17073771645⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102538⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-288,0,1050678⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636160⟩ v :=
  deriveRows (r93.omitted v hc h sound93 rfl)
def r96 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound96 : r96.Sound := confirm (p := r96)
theorem miss96 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66833282403⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1199848⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733470⟩ v :=
  deriveRows (r96.omitted v hc h sound96 rfl)
def r99 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,173,83,9,5,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2565021,2549424,2200274,2716382⟩⟩
theorem sound99 : r99.Sound := confirm (p := r99)
theorem miss99 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22970,-75087,64206635826⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1199222⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-300,0,1494360⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65732844⟩ v :=
  deriveRows (r99.omitted v hc h sound99 rfl)
def r102 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,174,83,11,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2130800,2731498⟩⟩
theorem sound102 : r102.Sound := confirm (p := r102)
theorem miss102 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-71421,64576531209⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1199452⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-372,0,3324960⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733074⟩ v :=
  deriveRows (r102.omitted v hc h sound102 rfl)
def r105 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,173,83,15,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,2039046,2716382⟩⟩
theorem sound105 : r105.Sound := confirm (p := r105)
theorem miss105 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-68127,64193600180⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1199560⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-496,0,4781952⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65733182⟩ v :=
  deriveRows (r105.omitted v hc h sound105 rfl)
def r108 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,173,94,11,7,24908,3135,206570,2929,186441,38567,2747490,⟨1222782,1346507,2334583,2549424,2217381,2005886⟩⟩
theorem sound108 : r108.Sound := confirm (p := r108)
theorem miss108 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨877808,0,-123725,108361,-34967,156685,-16561,-15060,16678367060⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102696⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-384,0,2390976⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636318⟩ v :=
  deriveRows (r108.omitted v hc h sound108 rfl)
def r111 : Round := ⟨⟨118,29,107,9,29,25,7,29,31⟩,false,175,94,14,24,21275,3135,206570,2929,186441,38979,2777880,⟨1235954,1361339,2398585,2577432,2241921,2478499⟩⟩
theorem sound111 : r111.Sound := confirm (p := r111)
theorem miss111 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨886146,0,-125385,109193,-18004,158835,-16048,-15300,16914377272⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-5,-9,-1103298⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-495,0,7977375⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,5,9,65636920⟩ v :=
  deriveRows (r111.omitted v hc h sound111 rfl)
def r114 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,306,75,12,104,22437,1273,53181,1143,45192,40923,2537460,⟨890019,871005,1673142,1979541,1895660,1239600⟩⟩
theorem sound114 : r114.Sound := confirm (p := r114)
theorem miss114 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨531765,0,19014,241923,167019,-60615,19938,2035,-14993110894⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-987089⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,30623775⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71156764⟩ v :=
  deriveRows (r114.omitted v hc h sound114 rfl)
def r117 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,207,87,19,44,22030,2431,142090,2250,126475,39717,2649396,⟨941092,1234642,2416911,2287068,1792971,2382225⟩⟩
theorem sound117 : r117.Sound := confirm (p := r117)
theorem miss117 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨805983,0,-293550,-218369,-333459,463500,29025,-61941,58915299105⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1101606⟩ v ∨
    Row.Holds ⟨0,0,0,-90,0,0,-580,0,19825200⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67339151⟩ v :=
  deriveRows (r117.omitted v hc h sound117 rfl)
def r120 : Round := ⟨⟨118,29,80,0,25,26,11,25,24⟩,false,179,75,14,14,14009,3135,206570,2929,186441,39803,2110428,⟨1060635,1391003,2608845,2674659,2148039,2964127⟩⟩
theorem sound120 : r120.Sound := confirm (p := r120)
theorem miss120 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874797,0,-330368,-248778,-369074,521362,26011,-70425,66465583814⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-15,-1199572⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-435,0,3151575⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,15,65733194⟩ v :=
  deriveRows (r120.omitted v hc h sound120 rfl)
def r123 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,184,76,9,4,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2162456,2941913⟩⟩
theorem sound123 : r123.Sound := confirm (p := r123)
theorem miss123 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-68904,66837860186⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068112⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-290,0,714400⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732805⟩ v :=
  deriveRows (r123.omitted v hc h sound123 rfl)
def r126 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,157,127,11,12,33850,3472,243536,3255,221030,37324,3869296,⟨1091996,1421936,2442483,2644466,2112286,2972559⟩⟩
theorem sound126 : r126.Sound := confirm (p := r126)
theorem miss126 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870852,0,-329940,-252106,-365417,507780,15363,-65004,66953746944⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-999556⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,5280288⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64484610⟩ v :=
  deriveRows (r126.omitted v hc h sound126 rfl)
def r129 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,206,17,26,26,17901,2484,144495,2301,128700,39999,365956,⟨952702,1253847,2453457,2403963,1865492,2423812⟩⟩
theorem sound129 : r129.Sound := confirm (p := r129)
theorem miss129 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨314027,0,-301145,-230139,-339841,471705,30504,-61514,60649844638⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-970260⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,13048371⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338876⟩ v :=
  deriveRows (r129.omitted v hc h sound129 rfl)
def r132 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,184,76,19,9,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2162456,2941913⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-68904,66822866936⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068487⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-580,0,2857600⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65733180⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r135 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,178,76,7,5,24976,3016,196533,2814,177072,38770,2079644,⟨1039154,1358816,2546097,2570800,2054492,2849423⟩⟩
theorem sound135 : r135.Sound := confirm (p := r135)
theorem miss135 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866876,0,-319662,-242734,-356163,498078,24703,-65242,64618909146⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068087⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-232,0,1198752⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65732780⟩ v :=
  deriveRows (r135.omitted v hc h sound135 rfl)
def r138 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,15,13,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound138 : r138.Sound := confirm (p := r138)
theorem miss138 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17055668175⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103000⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-512,0,4358368⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636622⟩ v :=
  deriveRows (r138.omitted v hc h sound138 rfl)
def r141 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,208,29,15,28,18363,2457,144846,2275,129025,40131,670605,⟨988908,1294233,2462319,2370403,1993050,2831262⟩⟩
theorem sound141 : r141.Sound := confirm (p := r141)
theorem miss141 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨493194,0,-305325,-233419,-340466,470925,28477,-64088,61854024125⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,8519504⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r141.omitted v hc h sound141 rfl)
def r144 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,14,19,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound144 : r144.Sound := confirm (p := r144)
theorem miss144 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-67848,66838763636⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,3657000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65733333⟩ v :=
  deriveRows (r144.omitted v hc h sound144 rfl)
def r147 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,174,65,14,19,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2130800,2922716⟩⟩
theorem sound147 : r147.Sound := confirm (p := r147)
theorem miss147 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-68415,64566489002⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199711⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,6927000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65733333⟩ v :=
  deriveRows (r147.omitted v hc h sound147 rfl)
def r150 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,177,65,19,19,17642,3135,206570,2929,186441,39391,1738286,⟨1049515,1376171,2581437,2687261,2166047,2971154⟩⟩
theorem sound150 : r150.Sound := confirm (p := r150)
theorem miss150 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨822129,0,-326656,-247533,-362675,515504,27042,-69651,65697308534⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,7056000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65733468⟩ v :=
  deriveRows (r150.omitted v hc h sound150 rfl)
def r153 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,163,75,5,7,51691,3016,196533,2814,177072,35740,1877934,⟨956954,1249526,2238592,2401796,1851374,2442145⟩⟩
theorem sound153 : r153.Sound := confirm (p := r153)
theorem miss153 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802566,0,-292572,-223030,-326269,455868,20244,-57158,59069604511⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,2481072⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r153.omitted v hc h sound153 rfl)
def r156 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,174,83,9,9,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2540325,2603584,2010561,2731498⟩⟩
theorem sound156 : r156.Sound := confirm (p := r156)
theorem miss156 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-241563,-360552,506717,24486,-66118,64581765564⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199317⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-290,0,2309000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65732939⟩ v :=
  deriveRows (r156.omitted v hc h sound156 rfl)
def r159 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,172,94,9,8,26725,3135,206570,2929,186441,38361,2732295,⟨1216196,1339091,2398704,2535420,2244807,2212961⟩⟩
theorem sound159 : r159.Sound := confirm (p := r159)
theorem miss159 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873639,0,-122895,107945,-22790,155610,-16728,-16275,16549549939⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1102672⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,2405070⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636294⟩ v :=
  deriveRows (r159.omitted v hc h sound159 rfl)
def r162 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,29,39,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-67848,66802555491⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1200616⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-870,0,14628000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65734238⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r165 : Round := ⟨⟨118,28,80,0,27,25,12,27,20⟩,false,176,83,19,29,26722,3045,199955,2842,180264,38570,2308544,⟨1028194,1344244,2597718,2544764,2112257,2706794⟩⟩
theorem sound165 : r165.Sound := confirm (p := r165)
theorem miss165 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨892766,0,-316050,-236270,-354880,497350,24186,-68903,63595881664⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-620,0,16032000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733776⟩ v :=
  deriveRows (r165.omitted v hc h sound165 rfl)
def r168 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,171,75,39,19,28542,3135,206570,2929,186441,38155,2019420,⟨1016155,1331675,2575508,2560939,2055799,2836607⟩⟩
theorem sound168 : r168.Sound := confirm (p := r168)
theorem miss168 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨842205,0,-315520,-237234,-351978,497930,23586,-67185,63403147170⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1200424⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-1240,0,22832000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65734046⟩ v :=
  deriveRows (r168.omitted v hc h sound168 rfl)
def r171 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,172,83,12,8,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2589584,2535420,2188083,2776860⟩⟩
theorem sound171 : r171.Sound := confirm (p := r171)
theorem miss171 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22558,-74634,63821071117⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-403,0,3126591⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733020⟩ v :=
  deriveRows (r171.omitted v hc h sound171 rfl)
def r174 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,179,83,44,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,1985488,2807078⟩⟩
theorem sound174 : r174.Sound := confirm (p := r174)
theorem miss174 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68494,66415551443⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1200829⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1395,0,18909450⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65734451⟩ v :=
  deriveRows (r174.omitted v hc h sound174 rfl)
def r177 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,44,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound177 : r177.Sound := confirm (p := r177)
theorem miss177 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66415551443⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200829⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1395,0,18909450⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734451⟩ v :=
  deriveRows (r177.omitted v hc h sound177 rfl)
def r180 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,241,64,53,143,96550,1273,53181,1143,45192,32473,1618720,⟨522685,689005,1625067,1392668,1073901,1578479⟩⟩
theorem sound180 : r180.Sound := confirm (p := r180)
theorem miss180 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨459552,0,-166320,-119149,-185811,274320,27385,-38436,32132459309⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,750757248⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r180.omitted v hc h sound180 rfl)
def r183 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,227,64,53,143,112513,1273,53181,1143,45192,30653,1526600,⟨493187,649805,1534781,1313624,1012609,1488375⟩⟩
theorem sound183 : r183.Sound := confirm (p := r183)
theorem miss183 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨435192,0,-156618,-112065,-174751,258318,24067,-36168,30239914319⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,874885536⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r183.omitted v hc h sound183 rfl)
def r186 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,170,75,51,69,16189,3375,235970,3161,213933,39541,2008044,⟨1203024,1560797,2809707,2670747,2344446,3224887⟩⟩
theorem sound186 : r186.Sound := confirm (p := r186)
theorem miss186 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨957531,0,-357773,-279589,-395976,534209,19204,-69109,73140805323⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-645330⟩ v ∨
    Row.Holds ⟨0,0,0,-140,0,0,-1508,0,58920680⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64130384⟩ v :=
  deriveRows (r186.omitted v hc h sound186 rfl)
def r189 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,9,19,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound189 : r189.Sound := confirm (p := r189)
theorem miss189 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,5264,-56701,52549101200⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999802⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-320,0,19359400⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484856⟩ v :=
  deriveRows (r189.omitted v hc h sound189 rfl)
def r192 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,180,83,19,24,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2036442,2822194⟩⟩
theorem sound192 : r192.Sound := confirm (p := r192)
theorem miss192 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-67730,66829121467⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1199952⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-580,0,6095000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65733574⟩ v :=
  deriveRows (r192.omitted v hc h sound192 rfl)
def r195 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,14,9,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound195 : r195.Sound := confirm (p := r195)
theorem miss195 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64575484338⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199479⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-465,0,3463500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733101⟩ v :=
  deriveRows (r195.omitted v hc h sound195 rfl)
def r198 : Round := ⟨⟨118,29,80,0,25,26,13,25,20⟩,false,180,83,24,4,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2243256,2822194⟩⟩
theorem sound198 : r198.Sound := confirm (p := r198)
theorem miss198 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-74499,66843924797⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-13,-1199582⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-725,0,1523750⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,13,65733204⟩ v :=
  deriveRows (r198.omitted v hc h sound198 rfl)
def r201 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,172,65,3,7,26725,3135,206570,2929,186441,38361,1690731,⟨1021715,1339091,2475108,2615126,2147504,2890424⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802734,0,-317376,-240288,-352020,500859,24935,-69432,63832234168⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199107⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-112,0,855136⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65732729⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r204 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,177,75,5,7,26757,3016,196533,2814,177072,38568,2033082,⟨1033674,1351530,2419262,2597208,2003722,2643815⟩⟩
theorem sound204 : r204.Sound := confirm (p := r204)
theorem miss204 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨859518,0,-317856,-242910,-355151,495264,23674,-62170,64249534469⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1284240⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r204.omitted v hc h sound204 rfl)
def r207 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,164,65,9,19,41258,3135,206570,2929,186441,36713,1614643,⟨977235,1279763,2366956,2499710,2051752,2761256⟩⟩
theorem sound207 : r207.Sound := confirm (p := r207)
theorem miss207 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771702,0,-302528,-228696,-334972,477427,22615,-66024,60785018414⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,8251200⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r207.omitted v hc h sound207 rfl)
def r210 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,173,83,23,15,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2802185,2549424,2200274,2792388⟩⟩
theorem sound210 : r210.Sound := confirm (p := r210)
theorem miss210 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-358665,503788,17208,-75087,64173776742⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1200074⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-864,0,9563904⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65733696⟩ v :=
  deriveRows (r210.omitted v hc h sound210 rfl)
def r213 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,173,75,14,14,24908,3135,206570,2929,186441,38567,2042172,⟨1027275,1346507,2565021,2589369,2039046,2868487⟩⟩
theorem sound213 : r213.Sound := confirm (p := r213)
theorem miss213 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨850353,0,-319232,-240120,-356252,503788,24348,-66749,64192597438⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1199586⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,5603850⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65733208⟩ v :=
  deriveRows (r213.omitted v hc h sound213 rfl)
def r216 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,180,83,29,39,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2824222,2647452,2285611,2822194⟩⟩
theorem sound216 : r216.Sound := confirm (p := r216)
theorem miss216 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,23275,-78258,66791272953⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1200898⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1020,0,14628000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65734520⟩ v :=
  deriveRows (r216.omitted v hc h sound216 rfl)
def r219 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,174,75,29,19,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2578911,2603584,2010561,2884427⟩⟩
theorem sound219 : r219.Sound := confirm (p := r219)
theorem miss219 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24673,-66118,64551173667⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1200106⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-900,0,13854000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733728⟩ v :=
  deriveRows (r219.omitted v hc h sound219 rfl)
def r222 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,161,127,9,19,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2813281,2794657,2406422,3101876⟩⟩
theorem sound222 : r222.Sound := confirm (p := r222)
theorem miss222 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20144,-76981,70425891520⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999802⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-320,0,3829800⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484856⟩ v :=
  deriveRows (r222.omitted v hc h sound222 rfl)
def r225 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,143,29,15,28,122558,2457,144846,2275,129025,28301,463580,⟨694718,904168,1730224,1656768,1389200,1972742⟩⟩
theorem sound225 : r225.Sound := confirm (p := r225)
theorem miss225 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨357149,0,-209450,-158279,-231071,323050,11447,-43743,42230613500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,56865984⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r225.omitted v hc h sound225 rfl)
def r228 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,232,35,84,194,62860,1639,77000,1491,66710,35827,809424,⟨743501,976349,1716881,1735659,1770820,1922169⟩⟩
theorem sound228 : r228.Sound := confirm (p := r228)
theorem miss228 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨444521,0,-232848,-186078,-258164,344421,18778,-70988,47234640914⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-313772⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,1041871350⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69303808⟩ v :=
  deriveRows (r228.omitted v hc h sound228 rfl)
def r231 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,174,83,29,29,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2736394,2563428,2212465,2731498⟩⟩
theorem sound231 : r231.Sound := confirm (p := r231)
theorem miss231 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,20899,-75540,64532097351⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1200598⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1020,0,20781000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65734220⟩ v :=
  deriveRows (r231.omitted v hc h sound231 rfl)
def r234 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,187,10,62,41,37153,2646,161910,2457,144846,37800,176139,⟨949626,1242204,2307939,2293635,1863328,2546587⟩⟩
theorem sound234 : r234.Sound := confirm (p := r234)
theorem miss234 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨201861,0,-292578,-219831,-328552,457002,23496,-61093,58946293430⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,98301546⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r234.omitted v hc h sound234 rfl)
def r237 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,214,36,69,79,25175,2275,129025,2100,114400,39550,863964,⟨1113514,1221998,2156682,2152758,2175160,2165274⟩⟩
theorem sound237 : r237.Sound := confirm (p := r237)
theorem miss237 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559836,0,-108484,97540,-12516,130900,-3924,-22402,14390077334⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-803026⟩ v ∨
    Row.Holds ⟨0,0,0,-160,0,0,-2100,0,140968800⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67433784⟩ v :=
  deriveRows (r237.omitted v hc h sound237 rfl)
def r240 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,182,36,10,10,74477,2275,129025,2100,114400,33950,736668,⟨955018,1045326,1850090,1841526,1859960,1882672⟩⟩
theorem sound240 : r240.Sound := confirm (p := r240)
theorem miss240 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨485532,0,-90308,86500,-7196,108500,-8564,-18434,11790032458⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-799708⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-330,0,9011475⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67430466⟩ v :=
  deriveRows (r240.omitted v hc h sound240 rfl)
def r243 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,151,18,11,11,46948,3441,239630,3225,217370,35841,327951,⟨1113800,1444550,2380071,2425368,2090328,3465338⟩⟩
theorem sound243 : r243.Sound := confirm (p := r243)
theorem miss243 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨317187,0,-330750,-263998,-358991,483750,9456,-59211,67850375872⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,6760224⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r243.omitted v hc h sound243 rfl)
def r246 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,181,10,125,83,47144,2646,161910,2457,144846,36666,170505,⟨920826,1203966,2237805,2223135,1805602,2467531⟩⟩
theorem sound246 : r246.Sound := confirm (p := r246)
theorem miss246 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨196155,0,-283140,-212517,-317728,442260,21996,-59125,56932600022⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1046794⟩ v ∨
    Row.Holds ⟨0,0,0,-168,0,0,-3402,0,498950928⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66628984⟩ v :=
  deriveRows (r246.omitted v hc h sound246 rfl)
def r249 : Round := ⟨⟨123,29,96,3,20,8,2,32,22⟩,true,176,74,31,131,10336,3285,224720,3074,203406,40210,2040625,⟨1265630,1557300,2953789,2501486,2294984,2887435⟩⟩
theorem sound249 : r249.Sound := confirm (p := r249)
theorem miss249 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨934915,0,-291670,-139986,-305529,417320,30217,-34758,56964473110⟩ v ∨
    Row.Holds ⟨74,0,0,20,2,-4,12,-6,-577173⟩ v ∨
    Row.Holds ⟨0,0,0,-264,0,0,-768,0,43650816⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,-2,3,-12,6,64455440⟩ v :=
  deriveRows (r249.omitted v hc h sound249 rfl)
def r252 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,176,74,9,4,12161,3255,221030,3045,199955,40005,2040625,⟨1288925,1585055,2570500,2535810,2451233,2610722⟩⟩
theorem sound252 : r252.Sound := confirm (p := r252)
theorem miss252 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨919745,0,-296130,-150655,-314942,412860,5315,-35438,58246297750⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,1,-3,-264371⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-130,0,607950⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64273709⟩ v :=
  deriveRows (r252.omitted v hc h sound252 rfl)
def r255 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,175,74,9,89,14013,3255,221030,3045,199955,39795,2029440,⟨1282100,1576499,2779475,2522067,2397119,2596412⟩⟩
theorem sound255 : r255.Sound := confirm (p := r255)
theorem miss255 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨915390,0,-294399,-149668,-313115,410445,21157,-34232,57844943350⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,7,-4,-265724⟩ v ∨
    Row.Holds ⟨0,0,0,-180,0,0,-190,0,12609900⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64275062⟩ v :=
  deriveRows (r255.omitted v hc h sound255 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
