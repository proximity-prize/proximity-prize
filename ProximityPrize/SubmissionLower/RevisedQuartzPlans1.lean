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

def r1 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,212,36,54,54,28256,2275,129025,2100,114400,39200,856008,⟨1103608,1210956,2137520,2133306,2155460,2184172⟩⟩
theorem sound1 : r1.Sound := confirm (p := r1)
theorem miss1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555192,0,-107348,96850,-11666,129500,-4214,-22154,14259185348⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-802040⟩ v ∨
    Row.Holds ⟨0,0,0,-110,0,0,-1650,0,85468350⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67432798⟩ v :=
  deriveRows (r1.omitted v hc h sound1 rfl)
def r4 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,165,75,73,45,18534,3472,243536,3255,221030,39060,2002230,⟨1165115,1516895,2669337,2569446,2411078,3078612⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨927270,0,-351780,-271351,-391986,533820,17289,-75992,71655162880⟩ v ∨
    Row.Holds ⟨75,0,0,20,3,-1,3,-6,-823388⟩ v ∨
    Row.Holds ⟨0,0,0,-92,0,0,-1998,0,63082928⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64308442⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
def r7 : Round := ⟨⟨126,29,89,0,24,21,14,24,24⟩,false,169,75,9,9,18077,3375,235970,3161,213933,39327,1996668,⟨1196438,1552094,2755202,2655840,2455044,3167858⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨952857,0,-355656,-277879,-394037,531048,18619,-74493,72803329522⟩ v ∨
    Row.Holds ⟨75,0,0,21,3,-1,3,-7,-642762⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-280,0,1807500⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-3,7,64127816⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r10 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,183,29,15,28,58438,2457,144846,2275,129025,35581,590980,⟨875758,1144208,2180744,2095928,1760800,2501062⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨440869,0,-268450,-204519,-298391,414050,21927,-56263,54306558500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,27114304⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r10.omitted v hc h sound10 rfl)
def r13 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,166,10,13,3,25476,3345,232190,3132,210395,38490,173415,⟨1198580,1552670,2304010,2308672,2364959,3683984⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨211485,0,-354090,-294122,-374572,516780,4662,-56287,72731351785⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-333445⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,1426544⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949570⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r16 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,148,15,28,20,79972,2987,193140,2786,173908,32534,243384,⟨856964,1118330,2015101,2094288,1693890,2224722⟩⟩
theorem sound16 : r16.Sound := confirm (p := r16)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52542019964⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1116172⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,48701730⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911936⟩ v :=
  deriveRows (r16.omitted v hc h sound16 rfl)
def r19 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,187,10,125,83,37153,2646,161910,2457,144846,37800,176139,⟨949626,1242204,2307939,2293635,1863328,2546587⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨201861,0,-292578,-219831,-328552,457002,23496,-61093,58855006430⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1046794⟩ v ∨
    Row.Holds ⟨0,0,0,-168,0,0,-3402,0,393206184⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66628984⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r22 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,151,29,15,28,109734,2457,144846,2275,129025,29757,489060,⟨730926,952176,1820328,1744600,1463520,2078406⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨373893,0,-221250,-167527,-244535,341250,13543,-46247,44645802500⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-875446⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,50915648⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981920⟩ v :=
  deriveRows (r22.omitted v hc h sound22 rfl)
def r25 : Round := ⟨⟨118,29,80,0,24,26,10,24,20⟩,false,181,75,17,9,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2596779,2703089,2129550,2837310⟩⟩
theorem sound25 : r25.Sound := confirm (p := r25)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,25880,-69901,67225318000⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-2,-16,-1199516⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-504,0,1867320⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,2,16,65733138⟩ v :=
  deriveRows (r25.omitted v hc h sound25 rfl)
def r28 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,180,75,14,9,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2662251,2688874,2077143,2980067⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26623,-68422,66848965931⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1199456⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-450,0,1828500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733078⟩ v :=
  deriveRows (r28.omitted v hc h sound28 rfl)
def r31 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66839323762⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199697⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733319⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r34 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,181,75,11,5,10376,3135,206570,2929,186441,40215,2133180,⟨1071755,1405835,2636253,2703089,2088240,2837310⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882945,0,-334080,-251664,-375511,527220,26621,-68806,67235251105⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-1,-17,-1199269⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-348,0,746928⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,1,17,65732891⟩ v :=
  deriveRows (r34.omitted v hc h sound34 rfl)
def r37 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,180,94,13,3,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2422846,2647452,2386549,2664709⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-17257,164210,-15448,-19160,17588291951⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102652⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-448,0,682640⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636274⟩ v :=
  deriveRows (r37.omitted v hc h sound37 rfl)
def r40 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound40 : r40.Sound := confirm (p := r40)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17072909575⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102560⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-256,0,1245248⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636182⟩ v :=
  deriveRows (r40.omitted v hc h sound40 rfl)
def r43 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,8,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17070480105⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102622⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-288,0,1576017⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636244⟩ v :=
  deriveRows (r43.omitted v hc h sound43 rfl)
def r46 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,5,3,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64591187403⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199074⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-186,0,554160⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65732696⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r49 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,180,75,14,9,12192,3135,206570,2929,186441,40009,2121804,⟨1066195,1398419,2702192,2688874,2077143,2980067⟩⟩
theorem sound49 : r49.Sound := confirm (p := r49)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨878871,0,-332224,-250221,-371211,524291,26691,-68422,66848045724⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1199479⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-465,0,1828500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733101⟩ v :=
  deriveRows (r49.omitted v hc h sound49 rfl)
def r52 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,174,83,7,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2656979,2563428,2212465,2731498⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22768,-75540,64586534643⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199194⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-256,0,1108320⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65732816⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r55 : Round := ⟨⟨118,29,80,0,27,25,14,27,20⟩,false,174,83,9,5,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2212465,2731498⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-75540,64584906177⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-11,-1199236⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-310,0,1385400⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,11,65732858⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r58 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,180,83,19,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2822194⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24922,-78258,66835922997⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-640,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r61 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,180,83,14,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2647452,2285611,2822194⟩⟩
theorem sound61 : r61.Sound := confirm (p := r61)
theorem miss61 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,24922,-78258,66835922997⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,3657000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r61.omitted v hc h sound61 rfl)
def r64 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,172,94,11,9,26725,3135,206570,2929,186441,38361,2732295,⟨1216196,1339091,2360209,2535420,2244807,1994648⟩⟩
theorem sound64 : r64.Sound := confirm (p := r64)
theorem miss64 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873639,0,-122895,107945,-34643,155610,-16594,-16275,16546135810⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1102761⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-396,0,3206760⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65636383⟩ v :=
  deriveRows (r64.omitted v hc h sound64 rfl)
def r67 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,183,94,21,23,14193,3045,199955,2842,180264,39991,2827635,⟨1270179,1395246,2454444,2641070,2336791,1855162⟩⟩
theorem sound67 : r67.Sound := confirm (p := r67)
theorem miss67 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨931519,0,-125067,113870,-53903,157325,-13329,-15649,16661952774⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1103507⟩ v ∨
    Row.Holds ⟨0,0,0,-48,0,0,-726,0,7492848⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65637129⟩ v :=
  deriveRows (r67.omitted v hc h sound67 rfl)
def r70 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,180,83,24,29,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2702192,2647452,2201294,2822194⟩⟩
theorem sound70 : r70.Sound := confirm (p := r70)
theorem miss70 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25278,-73959,66815638434⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1200289⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-775,0,9142500⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65733911⟩ v :=
  deriveRows (r70.omitted v hc h sound70 rfl)
def r73 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,15,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound73 : r73.Sound := confirm (p := r73)
theorem miss73 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64193600180⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199560⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-496,0,4781952⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733182⟩ v :=
  deriveRows (r73.omitted v hc h sound73 rfl)
def r76 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,173,83,21,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1960261,2716382⟩⟩
theorem sound76 : r76.Sound := confirm (p := r76)
theorem miss76 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-66476,64187352326⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1199722⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-682,0,6575184⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65733344⟩ v :=
  deriveRows (r76.omitted v hc h sound76 rfl)
def r79 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,175,75,11,13,28512,3045,199955,2842,180264,38367,2010918,⟨1022714,1336958,2545355,2531006,1943088,2691975⟩⟩
theorem sound79 : r79.Sound := confirm (p := r79)
theorem miss79 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866607,0,-314244,-234873,-352804,494508,24018,-64321,63253073869⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199482⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-360,0,4789680⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733104⟩ v :=
  deriveRows (r79.omitted v hc h sound79 rfl)
def r82 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,179,83,34,29,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2633448,2025559,2807078⟩⟩
theorem sound82 : r82.Sound := confirm (p := r82)
theorem miss82 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨895749,0,-330368,-247370,-372645,521362,24938,-68762,66426298253⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1200559⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1085,0,14707350⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65734181⟩ v :=
  deriveRows (r82.omitted v hc h sound82 rfl)
def r85 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,177,75,13,21,24932,3045,199955,2842,180264,38773,2033082,⟨1033674,1351530,2534144,2558522,1925552,2721613⟩⟩
theorem sound85 : r85.Sound := confirm (p := r85)
theorem miss85 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874893,0,-317856,-237667,-356956,500192,24378,-64944,63981764841⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1199708⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-406,0,7678440⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65733330⟩ v :=
  deriveRows (r85.omitted v hc h sound85 rfl)
def r88 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,194,87,6,42,42754,2431,142090,2250,126475,37364,2488482,⟨884789,1159814,2310191,2148644,1837782,2236612⟩⟩
theorem sound88 : r88.Sound := confirm (p := r88)
theorem miss88 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762186,0,-275025,-204186,-312152,434250,25273,-62778,55167483713⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1101279⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,12868352⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67338824⟩ v :=
  deriveRows (r88.omitted v hc h sound88 rfl)
def r91 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,174,83,14,14,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2171442,2731498⟩⟩
theorem sound91 : r91.Sound := confirm (p := r91)
theorem miss91 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-73290,64570249983⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-465,0,5195250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65733236⟩ v :=
  deriveRows (r91.omitted v hc h sound91 rfl)
def r94 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,174,75,9,13,30302,3045,199955,2842,180264,38164,1999836,⟨1017234,1329672,2531714,2517248,1932416,2677156⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨862464,0,-312438,-233476,-350728,491666,23698,-63956,62886331562⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1199430⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-300,0,4242000⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65733052⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r97 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,180,83,23,13,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2647452,2285611,2901084⟩⟩
theorem sound97 : r97.Sound := confirm (p := r97)
theorem miss97 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-373659,524291,24316,-78258,66831121917⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1199902⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-792,0,4095840⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65733524⟩ v :=
  deriveRows (r97.omitted v hc h sound97 rfl)
def r100 : Round := ⟨⟨118,29,80,0,26,25,13,26,20⟩,false,180,83,24,14,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2662251,2647452,2243256,2822194⟩⟩
theorem sound100 : r100.Sound := confirm (p := r100)
theorem miss100 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-248808,-374787,524291,25210,-75912,66833362421⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1199846⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-750,0,4571250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65733468⟩ v :=
  deriveRows (r100.omitted v hc h sound100 rfl)
def r103 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,174,83,13,11,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2617736,2563428,2090389,2731498⟩⟩
theorem sound103 : r103.Sound := confirm (p := r103)
theorem miss103 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,23238,-69783,64574437467⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1199506⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-434,0,3879120⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65733128⟩ v :=
  deriveRows (r103.omitted v hc h sound103 rfl)
def r106 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,173,83,17,11,24908,3135,206570,2929,186441,38567,2330260,⟨1027275,1346507,2603660,2549424,1999464,2716382⟩⟩
theorem sound106 : r106.Sound := confirm (p := r106)
theorem miss106 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870801,0,-319232,-238742,-359793,503788,22898,-67112,64191517562⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1199614⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-558,0,5379696⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65733236⟩ v :=
  deriveRows (r106.omitted v hc h sound106 rfl)
def r109 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,174,94,9,17,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2229651,2017124⟩⟩
theorem sound109 : r109.Sound := confirm (p := r109)
theorem miss109 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-35291,157760,-16402,-15180,16799884969⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1102908⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-320,0,4156200⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65636530⟩ v :=
  deriveRows (r109.omitted v hc h sound109 rfl)
def r112 : Round := ⟨⟨118,29,107,9,29,25,7,29,25⟩,false,174,94,19,24,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2385793,2563428,2229651,2237843⟩⟩
theorem sound112 : r112.Sound := confirm (p := r112)
theorem miss112 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-23372,157760,-16230,-15180,16778172089⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-5,-9,-1103468⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-660,0,11545000⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,5,9,65637090⟩ v :=
  deriveRows (r112.omitted v hc h sound112 rfl)
def r115 : Round := ⟨⟨105,25,71,0,25,21,8,25,15⟩,false,206,87,14,49,23624,2431,142090,2250,126475,39536,2637018,⟨936761,1228886,2405819,2276420,1824740,2371024⟩⟩
theorem sound115 : r115.Sound := confirm (p := r115)
theorem miss115 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨802614,0,-292125,-217278,-331820,461250,28745,-62288,58626065765⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-13,-1101606⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-435,0,17716500⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,13,67339151⟩ v :=
  deriveRows (r115.omitted v hc h sound115 rfl)
def r118 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,180,65,14,9,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2159569,3019592⟩⟩
theorem sound118 : r118.Sound := confirm (p := r118)
theorem miss118 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-69171,66848765886⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1199461⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,1828500⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733083⟩ v :=
  deriveRows (r118.omitted v hc h sound118 rfl)
def r121 : Round := ⟨⟨118,29,80,0,25,26,12,25,24⟩,false,174,75,5,1,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2540325,2603584,2130800,2884427⟩⟩
theorem sound121 : r121.Sound := confirm (p := r121)
theorem miss121 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24486,-70038,64593552556⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1199013⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-174,0,277080⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732635⟩ v :=
  deriveRows (r121.omitted v hc h sound121 rfl)
def r124 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,155,75,5,7,65939,3016,196533,2814,177072,34124,1789278,⟨913114,1191238,2135352,2290132,1764318,2326905⟩⟩
theorem sound124 : r124.Sound := confirm (p := r124)
theorem miss124 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨770022,0,-278124,-211670,-309765,433356,18284,-54294,56109644535⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1068071⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3164976⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732764⟩ v :=
  deriveRows (r124.omitted v hc h sound124 rfl)
def r127 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,181,76,9,4,19633,3016,196533,2814,177072,39376,2113454,⟨1055594,1380674,2586447,2612050,2128535,2895668⟩⟩
theorem sound127 : r127.Sound := confirm (p := r127)
theorem miss127 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨879122,0,-325080,-246976,-362370,506520,25603,-67749,65727900041⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1068112⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-290,0,981550⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65732805⟩ v :=
  deriveRows (r127.omitted v hc h sound127 rfl)
def r130 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,164,65,3,7,41258,3135,206570,2929,186441,36713,1614643,⟨977235,1279763,2366956,2499710,2051752,2761256⟩⟩
theorem sound130 : r130.Sound := confirm (p := r130)
theorem miss130 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771702,0,-302528,-228696,-334972,477427,22615,-66024,60801539264⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199107⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-112,0,1320192⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65732729⟩ v :=
  deriveRows (r130.omitted v hc h sound130 rfl)
def r133 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,184,76,19,14,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2121056,2941913⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-67486,66817869186⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068612⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-580,0,4286400⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733305⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r136 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,10,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound136 : r136.Sound := confirm (p := r136)
theorem miss136 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17322383539⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1102814⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-416,0,2262689⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636436⟩ v :=
  deriveRows (r136.omitted v hc h sound136 rfl)
def r139 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,15,15,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound139 : r139.Sound := confirm (p := r139)
theorem miss139 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17053473815⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103056⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-512,0,4980992⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636678⟩ v :=
  deriveRows (r139.omitted v hc h sound139 rfl)
def r142 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,206,17,53,53,17901,2484,144495,2301,128700,39999,365956,⟨952702,1253847,2453457,2403963,1865492,2423812⟩⟩
theorem sound142 : r142.Sound := confirm (p := r142)
theorem miss142 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨314027,0,-301145,-230139,-339841,471705,30504,-61514,60595845988⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-971610⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-1566,0,52193484⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67340226⟩ v :=
  deriveRows (r142.omitted v hc h sound142 rfl)
def r145 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,178,65,9,19,15825,3135,206570,2929,186441,39597,1747797,⟨1055075,1383587,2556222,2701688,2219318,2987300⟩⟩
theorem sound145 : r145.Sound := confirm (p := r145)
theorem miss145 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826008,0,-328512,-248982,-364806,518433,26675,-71988,66087436696⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1199557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-280,0,3164600⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733179⟩ v :=
  deriveRows (r145.omitted v hc h sound145 rfl)
def r148 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,182,76,14,14,17852,3016,196533,2814,177072,39578,2124724,⟨1061074,1387960,2599897,2625800,2098868,2911083⟩⟩
theorem sound148 : r148.Sound := confirm (p := r148)
theorem miss148 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨883204,0,-326886,-248390,-364439,509334,25903,-66738,66083045006⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068487⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-435,0,4016250⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733180⟩ v :=
  deriveRows (r148.omitted v hc h sound148 rfl)
def r151 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,17,15,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound151 : r151.Sound := confirm (p := r151)
theorem miss151 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17050809235⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1103124⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-576,0,5603616⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636746⟩ v :=
  deriveRows (r151.omitted v hc h sound151 rfl)
def r154 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,174,65,14,9,23092,3135,206570,2929,186441,38773,1709753,⟨1032835,1353923,2540325,2643980,2090389,2922716⟩⟩
theorem sound154 : r154.Sound := confirm (p := r154)
theorem miss154 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨810492,0,-321088,-243186,-356282,506717,26109,-66777,64576182252⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1199461⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-435,0,3463500⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733083⟩ v :=
  deriveRows (r154.omitted v hc h sound154 rfl)
def r157 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,19,19,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound157 : r157.Sound := confirm (p := r157)
theorem miss157 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨899907,0,-332224,-250221,-373374,524291,26316,-68422,66834122592⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1199827⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-580,0,4876000⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733449⟩ v :=
  deriveRows (r157.omitted v hc h sound157 rfl)
def r160 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,172,83,10,8,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2628453,2535420,2188083,2776860⟩⟩
theorem sound160 : r160.Sound := confirm (p := r160)
theorem miss160 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22050,-74634,63822452113⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1199362⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-352,0,2645577⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65732984⟩ v :=
  deriveRows (r160.omitted v hc h sound160 rfl)
def r163 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,177,83,19,19,24932,3045,199955,2842,180264,38773,2321158,⟨1033674,1351530,2650691,2558522,2123780,2721613⟩⟩
theorem sound163 : r163.Sound := confirm (p := r163)
theorem miss163 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨897001,0,-317856,-237667,-356956,500192,24150,-69307,63973467419⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1199922⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-640,0,9972000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65733544⟩ v :=
  deriveRows (r163.omitted v hc h sound163 rfl)
def r166 : Round := ⟨⟨118,28,80,0,27,25,11,27,20⟩,false,176,75,17,21,26722,3045,199955,2842,180264,38570,2022000,⟨1028194,1344244,2597718,2544764,2072176,2706794⟩⟩
theorem sound166 : r166.Sound := confirm (p := r166)
theorem miss166 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870750,0,-316050,-236270,-354880,497350,24186,-67392,63606295564⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,2,-14,-1199884⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-558,0,10581120⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-2,14,65733506⟩ v :=
  deriveRows (r166.omitted v hc h sound166 rfl)
def r169 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,181,10,62,41,47144,2646,161910,2457,144846,36666,170505,⟨920826,1203966,2237805,2223135,1805602,2467531⟩⟩
theorem sound169 : r169.Sound := confirm (p := r169)
theorem miss169 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨196155,0,-283140,-212517,-317728,442260,21996,-59125,57021148412⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1044379⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,124737732⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66626569⟩ v :=
  deriveRows (r169.omitted v hc h sound169 rfl)
def r172 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,172,83,10,10,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2589584,2535420,2188083,2776860⟩⟩
theorem sound172 : r172.Sound := confirm (p := r172)
theorem miss172 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,22558,-74634,63821071117⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1199398⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-341,0,3233483⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65733020⟩ v :=
  deriveRows (r172.omitted v hc h sound172 rfl)
def r175 : Round := ⟨⟨118,28,80,0,26,25,9,26,20⟩,false,176,75,19,27,26722,3045,199955,2842,180264,38570,2022000,⟨1028194,1344244,2558996,2544764,1992840,2706794⟩⟩
theorem sound175 : r175.Sound := confirm (p := r175)
theorem miss175 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870750,0,-316050,-236270,-354880,497350,24338,-65196,63599738664⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-16,-1200054⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-600,0,14963200⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,16,65733676⟩ v :=
  deriveRows (r175.omitted v hc h sound175 rfl)
def r178 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,181,75,29,34,17772,3045,199955,2842,180264,39585,2077410,⟨1055594,1380674,2627201,2613554,2007120,2780889⟩⟩
theorem sound178 : r178.Sound := confirm (p := r178)
theorem miss178 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891465,0,-325080,-243255,-365260,511560,25938,-66511,65425295689⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1200496⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-900,0,18658500⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65734118⟩ v :=
  deriveRows (r178.omitted v hc h sound178 rfl)
def r181 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,172,75,19,9,26725,3135,206570,2929,186441,38361,2030796,⟨1021715,1339091,2746925,2575154,2067329,2852547⟩⟩
theorem sound181 : r181.Sound := confirm (p := r181)
theorem miss181 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨846279,0,-317376,-238677,-354115,500859,20034,-67590,63808488709⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-700,0,5344600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65733348⟩ v :=
  deriveRows (r181.omitted v hc h sound181 rfl)
def r184 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,143,127,3,7,54093,3568,251072,3348,228098,34808,3624076,⟨1016310,1324450,2521537,2500177,2150336,2770568⟩⟩
theorem sound184 : r184.Sound := confirm (p := r184)
theorem miss184 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796540,0,-308140,-235911,-340007,475416,13448,-67855,62398879108⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,1730912⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r184.omitted v hc h sound184 rfl)
def r187 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,129,127,3,7,81270,3568,251072,3348,228098,31728,3292416,⟨924960,1202720,2294625,2271137,1951158,2512884⟩⟩
theorem sound187 : r187.Sound := confirm (p := r187)
theorem miss187 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737040,0,-277760,-211761,-305203,428544,8240,-60757,56140450176⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-999298⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-128,0,2600576⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484352⟩ v :=
  deriveRows (r187.omitted v hc h sound187 rfl)
def r190 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,180,94,9,8,12192,3135,206570,2929,186441,40009,2853855,⟨1268884,1398419,2502504,2647452,2344703,2312489⟩⟩
theorem sound190 : r190.Sound := confirm (p := r190)
theorem miss190 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨906991,0,-129535,111273,-25118,164210,-15088,-17323,17587491771⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1102672⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,1097100⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65636294⟩ v :=
  deriveRows (r190.omitted v hc h sound190 rfl)
def r193 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,178,75,19,9,15825,3135,206570,2929,186441,39597,2099052,⟨1055075,1383587,2835881,2660444,2136509,2948187⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨870723,0,-328512,-247335,-366937,518433,22548,-70020,66080744803⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1199726⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-700,0,3164600⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65733348⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
def r196 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,174,75,14,9,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2578911,2603584,2010561,2884427⟩⟩
theorem sound196 : r196.Sound := confirm (p := r196)
theorem miss196 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24673,-66118,64576376117⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1199456⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-450,0,3463500⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65733078⟩ v :=
  deriveRows (r196.omitted v hc h sound196 rfl)
def r199 : Round := ⟨⟨118,29,80,0,24,26,9,24,20⟩,false,182,83,15,7,8559,3135,206570,2929,186441,40421,2446720,⟨1077315,1413251,2610298,2717304,2099337,2852426⟩⟩
theorem sound199 : r199.Sound := confirm (p := r199)
theorem miss199 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨908223,0,-335936,-253107,-377648,530149,26164,-69190,67608112709⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-17,-1199416⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-448,0,1095296⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,17,65733038⟩ v :=
  deriveRows (r199.omitted v hc h sound199 rfl)
def r202 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,184,76,7,5,14290,3016,196533,2814,177072,39982,2147264,⟨1072034,1402532,2626797,2653300,2121056,2941913⟩⟩
theorem sound202 : r202.Sound := confirm (p := r202)
theorem miss202 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨891368,0,-330498,-251218,-368577,514962,26503,-67486,66838859736⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068087⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-232,0,685824⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65732780⟩ v :=
  deriveRows (r202.omitted v hc h sound202 rfl)
def r205 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,187,76,19,4,8947,3016,196533,2814,177072,40588,2181074,⟨1088474,1424390,2667147,2694550,2154338,2988158⟩⟩
theorem sound205 : r205.Sound := confirm (p := r205)
theorem miss205 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨903614,0,-335916,-255460,-374784,523404,27403,-68608,67937673331⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1068362⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-580,0,894500⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733055⟩ v :=
  deriveRows (r205.omitted v hc h sound205 rfl)
def r208 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,180,65,29,19,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2159569,3019592⟩⟩
theorem sound208 : r208.Sound := confirm (p := r208)
theorem miss208 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨833766,0,-332224,-251880,-369068,524291,27975,-69171,66822559991⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1200116⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-870,0,7314000⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65733738⟩ v :=
  deriveRows (r208.omitted v hc h sound208 rfl)
def r211 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,174,83,12,10,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2817200,2563428,2212465,2807916⟩⟩
theorem sound211 : r211.Sound := confirm (p := r211)
theorem miss211 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-360807,506717,17639,-75540,64572266179⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1199562⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-468,0,3301870⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65733184⟩ v :=
  deriveRows (r211.omitted v hc h sound211 rfl)
def r214 : Round := ⟨⟨118,29,80,0,31,25,14,31,22⟩,false,172,83,21,13,26725,3135,206570,2929,186441,38361,2317320,⟨1021715,1339091,2746925,2535420,2188083,2776860⟩⟩
theorem sound214 : r214.Sound := confirm (p := r214)
theorem miss214 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866643,0,-317376,-237304,-356523,500859,18661,-74634,63801353563⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,6,-11,-1199912⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-770,0,8230684⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-6,11,65733534⟩ v :=
  deriveRows (r214.omitted v hc h sound214 rfl)
def r217 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,174,83,14,19,23092,3135,206570,2929,186441,38773,2343200,⟨1032835,1353923,2656979,2563428,2212465,2731498⟩⟩
theorem sound217 : r217.Sound := confirm (p := r217)
theorem miss217 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨874959,0,-321088,-240180,-361935,506717,22768,-75540,64563736119⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1199782⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-480,0,6927000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65733404⟩ v :=
  deriveRows (r217.omitted v hc h sound217 rfl)
def r220 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,161,127,9,9,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2774056,2794657,2406422,3101876⟩⟩
theorem sound220 : r220.Sound := confirm (p := r220)
theorem miss220 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20601,-76981,70437444384⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-999504⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-310,0,1914900⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64484558⟩ v :=
  deriveRows (r220.omitted v hc h sound220 rfl)
def r223 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,161,127,19,19,19151,3568,251072,3348,228098,38768,4050496,⟨1133760,1480960,2774056,2794657,2406422,3101876⟩⟩
theorem sound223 : r223.Sound := confirm (p := r223)
theorem miss223 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨873040,0,-347200,-266961,-384755,535680,20601,-76981,70416509664⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-1000044⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-620,0,7659600⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64485098⟩ v :=
  deriveRows (r223.omitted v hc h sound223 rfl)
def r226 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,183,83,39,39,14193,3045,199955,2842,180264,39991,2396842,⟨1066554,1395246,2734745,2641070,2192918,2810527⟩⟩
theorem sound226 : r226.Sound := confirm (p := r226)
theorem miss226 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨922411,0,-328692,-246049,-369412,517244,26298,-71731,66140502589⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1201042⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1280,0,22705600⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65734664⟩ v :=
  deriveRows (r226.omitted v hc h sound226 rfl)
def r229 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,159,18,23,23,31703,3441,239630,3225,217370,37569,345159,⟨1168160,1516550,2498111,2546480,2195536,3639170⟩⟩
theorem sound229 : r229.Sound := confirm (p := r229)
theorem miss229 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨331083,0,-348390,-278550,-378879,509550,10800,-62315,71494439944⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-334249⟩ v ∨
    Row.Holds ⟨0,0,0,-48,0,0,-552,0,18259776⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63950374⟩ v :=
  deriveRows (r229.omitted v hc h sound229 rfl)
def r232 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,177,83,39,39,24932,3045,199955,2842,180264,38773,2321158,⟨1033674,1351530,2650691,2558522,2123780,2721613⟩⟩
theorem sound232 : r232.Sound := confirm (p := r232)
theorem miss232 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨897001,0,-317856,-237667,-356956,500192,24150,-69307,63930041659⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1201042⟩ v ∨
    Row.Holds ⟨0,0,0,-80,0,0,-1280,0,39888000⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65734664⟩ v :=
  deriveRows (r232.omitted v hc h sound232 rfl)
def r235 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,174,75,29,19,23092,3135,206570,2929,186441,38773,2053548,⟨1032835,1353923,2617736,2603584,2010561,2884427⟩⟩
theorem sound235 : r235.Sound := confirm (p := r235)
theorem miss235 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨854427,0,-321088,-241563,-358389,506717,24621,-66118,64549312563⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1200154⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-930,0,13854000⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65733776⟩ v :=
  deriveRows (r235.omitted v hc h sound235 rfl)
def r238 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,266,64,53,143,68045,1273,53181,1143,45192,35723,1783220,⟨575360,759005,1786292,1533818,1183351,1739379⟩⟩
theorem sound238 : r238.Sound := confirm (p := r238)
theorem miss238 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨503052,0,-183645,-131799,-205561,302895,33310,-42486,35512003934⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096565⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,529102368⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71266240⟩ v :=
  deriveRows (r238.omitted v hc h sound238 rfl)
def r241 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,165,18,11,11,20270,3441,239630,3225,217370,38865,358065,⟨1208930,1570550,2586641,2637314,2274442,3769544⟩⟩
theorem sound241 : r241.Sound := confirm (p := r241)
theorem miss241 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨341505,0,-361620,-289464,-393795,528900,11808,-64643,74273247040⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-333553⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,2918592⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949678⟩ v :=
  deriveRows (r241.omitted v hc h sound241 rfl)
def r244 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,198,29,31,57,34393,2457,144846,2275,129025,38311,638755,⟨943648,1234223,2349689,2260613,1900150,2699182⟩⟩
theorem sound244 : r244.Sound := confirm (p := r244)
theorem miss244 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨472264,0,-290575,-221859,-323636,448175,25857,-60958,58793661995⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-876526⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-896,0,63829696⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66983000⟩ v :=
  deriveRows (r244.omitted v hc h sound244 rfl)
def r247 : Round := ⟨⟨124,30,104,5,0,15,0,20,22⟩,true,146,11,12,2000000,58042,3410,235755,3195,213740,34585,176916,⟨1160485,1375475,2127635,2613232,2127635,2395012⟩⟩
theorem sound247 : r247.Sound := confirm (p := r247)
theorem miss247 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨203519,0,-214990,-27282,-231385,290350,-33178,-33178,40168773790⟩ v ∨
    Row.Holds ⟨11,0,0,35,-13,-6,-15,-15,-326868⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-52,0,1509040754520⟩ v ∨
    Row.Holds ⟨-11,0,0,-35,13,5,15,15,64074064⟩ v :=
  deriveRows (r247.omitted v hc h sound247 rfl)
def r250 : Round := ⟨⟨122,29,96,3,20,8,2,32,14⟩,true,170,74,16,59,23274,3255,221030,3045,199955,38745,1973515,⟨1225400,1506840,2856858,2419239,2219778,2486929⟩⟩
theorem sound250 : r250.Sound := confirm (p := r250)
theorem miss250 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨893615,0,-281440,-137499,-300160,398370,27321,-33009,55112350765⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,12,-6,-444182⟩ v ∨
    Row.Holds ⟨0,0,0,-120,0,0,-408,0,23737440⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-12,6,64453520⟩ v :=
  deriveRows (r250.omitted v hc h sound250 rfl)
def r253 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,176,74,19,9,12161,3255,221030,3045,199955,40005,2040625,⟨1288925,1585055,2570500,2535810,2451233,2610722⟩⟩
theorem sound253 : r253.Sound := confirm (p := r253)
theorem miss253 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨919745,0,-296130,-150655,-314942,412860,5315,-35438,58236096475⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,1,-3,-264626⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-260,0,2431800⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64273964⟩ v :=
  deriveRows (r253.omitted v hc h sound253 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
