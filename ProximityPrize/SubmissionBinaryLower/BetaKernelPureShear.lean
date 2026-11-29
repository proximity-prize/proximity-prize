import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 10000000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace PureShearRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n 0 (n 1 z z) z)))), .le⟩
def r2 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) (n 0 z (n 10485760 z z))) (n 0 (n 0 z (n (-1048576) z z)) z)) (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) (n 0 (n 0 z (n 1048576 z z)) (n 0 z (n 8388608 z (n (-4194304) z z)))))), .le⟩
def r3 : Row := ⟨(n 5242874 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048575) z z)))))), .le⟩
def r4 : Row := ⟨(n 2621425 (n 0 z (n 0 (n 0 z (n 1048576 z z)) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n (-524288) z z)))))), .le⟩
def r5 : Row := ⟨(n (-1) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z)))), .le⟩
def r6 : Row := ⟨(n 0 z (n 0 z (n 0 z (n (-1) z z)))), .le⟩
def r7 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z), .le⟩
def r8 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r10 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z), .le⟩
def r11 : Row := ⟨(n 0 (n 0 (n 1 z z) z) (n 0 z (n 0 z (n (-2097152) z z)))), .eq⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) (n 0 (n 1 z z) z)), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 1 (n 0 (n (-2097152) z z) z) z)) z), .eq⟩
def r14 : Row := ⟨(n 0 (n 1 z z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048575) z z)))))), .eq⟩
def r15 : Row := ⟨(n (-1482999) (n 0 (n 0 z (n 0 (n 2097152 z z) z)) (n 0 z (n 0 (n 2097152 z z) z))) (n 0 (n 0 z (n 0 (n 2097152 z z) z)) (n 0 z (n 0 (n 2097152 z z) z)))), .le⟩
def r16 : Row := ⟨(n (-1069545) (n 1 (n 0 z (n 0 (n 2097152 z z) z)) (n 0 z (n 0 (n (-6291456) z z) z))) (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 0 z (n 0 (n (-10485760) z z) z)))), .le⟩
def r17 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 1 z z)), .le⟩
def r18 : Row := ⟨(n (-29999) (n 0 z (n 3 z z)) (n 0 z (n 1 z z))), .le⟩
def r19 : Row := ⟨(n 0 (n 0 (n (-1) (n 1 z z) z) z) (n 0 (n (-1) z z) z)), .eq⟩
def r20 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 0 z (n 0 (n 1 z z) z))), .eq⟩
def r21 : Row := ⟨(n 2097152 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z))), .eq⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) (n (-5242880) z z)) z) z) (n 0 (n 0 (n 0 z (n (-2097152) z z)) (n 1 z z)) (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r23 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 (n 0 z (n 2 z z)) (n 0 (n (-1) z z) z))), .eq⟩
def r24 : Row := ⟨(n 2097152 (n 0 (n 0 (n 0 z (n (-1048576) z z)) (n 0 z (n (-2097152) z z))) (n 0 z (n 1 z z))) (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r25 : Row := ⟨(n 0 (n 0 (n (-4) (n (-9) z z) z) (n 27 z (n (-10) z z))) (n 0 z (n 0 (n 3 z z) z))), .le⟩
def r26 : Row := ⟨(n 356161991 (n 0 (n (-214) z z) (n 938 z z)) (n 0 (n (-214) z z) (n (-214) z z))), .lt⟩
def r27 : Row := ⟨(n 9317573 (n 0 (n (-34) z z) z) (n (-48) (n (-34) z z) (n (-34) z z))), .lt⟩
def r28 : Row := ⟨(n 14560448 (n (-1) (n (-34) z z) z) (n (-47) (n (-34) z z) (n (-34) z z))), .lt⟩
def r29 : Row := ⟨(n (-32489961303303858817) (n 5907128384520 (n 11604359488235 z z) (n (-5970626545802) z z)) (n (-1015976658520) (n 5718397180176 z z) (n (-1763375604) z z))), .le⟩
def r30 : Row := ⟨(n (-32489965277354207270) (n 5907128046271 (n 11604360870420 z z) (n (-5970619389144) z z)) (n (-1015977561056) (n 5718398899398 z z) (n (-1761328839) z z))), .le⟩
def r31 : Row := ⟨(n (-32489963008244399530) (n 5907127143735 (n 11604362848404 z z) (n (-5970619389144) z z)) (n (-1015975697808) (n 5718400877382 z z) (n (-1759350855) z z))), .le⟩
def r32 : Row := ⟨(n (-64979922588187790154) (n 11814256765691 (n 23208718969891 z z) (n (-11941253088219) z z)) (n (-2031953316464) (n 11436794357110 z z) (n (-3526751207) z z))), .le⟩
def r33 : Row := ⟨(n (-64979930536288487060) (n 11814256089193 (n 23208721734261 z z) (n (-11941238774903) z z)) (n (-2031955121536) (n 11436797795554 z z) (n (-3522657677) z z))), .le⟩
def r34 : Row := ⟨(n (-64979925998068871580) (n 11814254284121 (n 23208725690229 z z) (n (-11941238774903) z z)) (n (-2031951395040) (n 11436801751522 z z) (n (-3518701709) z z))), .le⟩
def r35 : Row := ⟨(n 361404866 (n (-1) (n (-214) z z) (n 938 z z)) (n 0 (n (-214) z z) (n (-214) z z))), .lt⟩
def r36 : Row := ⟨(n (-978644384432373122594) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z)) (n 0 (n 243873668698644 z z) (n 3114141268 z z))), .le⟩
def r37 : Row := ⟨(n (-244658530062681084636) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z)) (n 0 (n 60969174331867 z z) (n 1614543223 z z))), .le⟩
def r38 : Row := ⟨(n (-1957288756333226740818) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z)) (n 0 (n 487747334274488 z z) (n 6228282536 z z))), .le⟩
def r39 : Row := ⟨(n (-1957268227969929172718) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z)) (n 0 (n 487753391532136 z z) (n 12916345784 z z))), .le⟩
end PureShearRowTable
namespace pureShear
open PureShearRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 26) || [26,27].contains i
def active0_1 (i : ℕ) : Bool := (i < 26) || [26,28].contains i
def active0_2 (i : ℕ) : Bool := (i < 26) || [26,29].contains i
def active0_3 (i : ℕ) : Bool := (i < 26) || [26,30].contains i
def active0_4 (i : ℕ) : Bool := (i < 26) || [26,31].contains i
def active0_5 (i : ℕ) : Bool := (i < 26) || [26,32].contains i
def active0_6 (i : ℕ) : Bool := (i < 26) || [26,33].contains i
def active0_7 (i : ℕ) : Bool := (i < 26) || [26,34].contains i
def active1_0 (i : ℕ) : Bool := (i < 26) || [27,35].contains i
def active1_1 (i : ℕ) : Bool := (i < 26) || [28,35].contains i
def active1_2 (i : ℕ) : Bool := (i < 26) || [29,35].contains i
def active1_3 (i : ℕ) : Bool := (i < 26) || [30,35].contains i
def active1_4 (i : ℕ) : Bool := (i < 26) || [31,35].contains i
def active1_5 (i : ℕ) : Bool := (i < 26) || [32,35].contains i
def active1_6 (i : ℕ) : Bool := (i < 26) || [33,35].contains i
def active1_7 (i : ℕ) : Bool := (i < 26) || [34,35].contains i
def active2_0 (i : ℕ) : Bool := (i < 26) || [27,36].contains i
def active2_1 (i : ℕ) : Bool := (i < 26) || [28,36].contains i
def active2_2 (i : ℕ) : Bool := (i < 26) || [29,36].contains i
def active2_3 (i : ℕ) : Bool := (i < 26) || [30,36].contains i
def active2_4 (i : ℕ) : Bool := (i < 26) || [31,36].contains i
def active2_5 (i : ℕ) : Bool := (i < 26) || [32,36].contains i
def active2_6 (i : ℕ) : Bool := (i < 26) || [33,36].contains i
def active2_7 (i : ℕ) : Bool := (i < 26) || [34,36].contains i
def active3_0 (i : ℕ) : Bool := (i < 26) || [27,37].contains i
def active3_1 (i : ℕ) : Bool := (i < 26) || [28,37].contains i
def active3_2 (i : ℕ) : Bool := (i < 26) || [29,37].contains i
def active3_3 (i : ℕ) : Bool := (i < 26) || [30,37].contains i
def active3_4 (i : ℕ) : Bool := (i < 26) || [31,37].contains i
def active3_5 (i : ℕ) : Bool := (i < 26) || [32,37].contains i
def active3_6 (i : ℕ) : Bool := (i < 26) || [33,37].contains i
def active3_7 (i : ℕ) : Bool := (i < 26) || [34,37].contains i
def active4_0 (i : ℕ) : Bool := (i < 26) || [27,38].contains i
def active4_1 (i : ℕ) : Bool := (i < 26) || [28,38].contains i
def active4_2 (i : ℕ) : Bool := (i < 26) || [29,38].contains i
def active4_3 (i : ℕ) : Bool := (i < 26) || [30,38].contains i
def active4_4 (i : ℕ) : Bool := (i < 26) || [31,38].contains i
def active4_5 (i : ℕ) : Bool := (i < 26) || [32,38].contains i
def active4_6 (i : ℕ) : Bool := (i < 26) || [33,38].contains i
def active4_7 (i : ℕ) : Bool := (i < 26) || [34,38].contains i
def active5_0 (i : ℕ) : Bool := (i < 26) || [27,39].contains i
def active5_1 (i : ℕ) : Bool := (i < 26) || [28,39].contains i
def active5_2 (i : ℕ) : Bool := (i < 26) || [29,39].contains i
def active5_3 (i : ℕ) : Bool := (i < 26) || [30,39].contains i
def active5_4 (i : ℕ) : Bool := (i < 26) || [31,39].contains i
def active5_5 (i : ℕ) : Bool := (i < 26) || [32,39].contains i
def active5_6 (i : ℕ) : Bool := (i < 26) || [33,39].contains i
def active5_7 (i : ℕ) : Bool := (i < 26) || [34,39].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0_0, active0_1, active0_2, active0_3, active0_4, active0_5, active0_6, active0_7, active1_0, active1_1, active1_2, active1_3, active1_4, active1_5, active1_6, active1_7, active2_0, active2_1, active2_2, active2_3, active2_4, active2_5, active2_6, active2_7, active3_0, active3_1, active3_2, active3_3, active3_4, active3_5, active3_6, active3_7, active4_0, active4_1, active4_2, active4_3, active4_4, active4_5, active4_6, active4_7, active5_0, active5_1, active5_2, active5_3, active5_4, active5_5, active5_6, active5_7] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 26
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 448790528
def mw1 : ℤ := 276987810973486092480675840
def mw2 : ℤ := 1706107388382095235927244800
def mw3 : ℤ := 1384938975564220586891673600
def mw4 : ℤ := 8530540167734264181974630400
def mw5 : ℤ := 112197525
def mw6 : ℤ := 461646325188073528963891200
def mw7 : ℤ := 2843514069236702998010265600
def mw8 : ℤ := 2769878108949680629009612800
def mw9 : ℤ := 17061073878984631931476377600
def mw10 : ℤ := 2769877950343260877986201600
def mw11 : ℤ := 17061080330632207936153190400
def mw12 : ℤ := 1137405627372259837351034880
def mw13 : ℤ := 2978479530913210170000
def mw14 : ℤ := 8749283622057554874375
def mw15 : ℤ := -297374546391589344316398855084000
def mw16 : ℤ := 148687273195794672158199427542000
def mw17 : ℤ := 123455290698704642309
def mw18 : ℤ := -297374275365790335778894438199700
def mw19 : ℤ := 148687137682895167889447219099850
def mw20 : ℤ := -297373876027185026396181631804500
def mw21 : ℤ := 148686938013592513198090815902250
def mw22 : ℤ := -1784247277843753460022222676751100
def mw23 : ℤ := 892123638921876730011111338375550
def mw24 : ℤ := 15554423954352160045
def mw25 : ℤ := 370365872096113926927
def mw26 : ℤ := -1784245651688959408797196175445300
def mw27 : ℤ := 892122825844479704398598087722650
def mw28 : ℤ := 15554388726363300943
def mw29 : ℤ := -1784243255657327552500919337074100
def mw30 : ℤ := 892121627828663776250459668537050
def mw31 : ℤ := 15554338506518136799
def mw32 : ℤ := 744618919684965507600
def mw33 : ℤ := 2187318076574586178575
def mw34 : ℤ := -223040977941877646900453080138800
def mw35 : ℤ := 111520488970938823450226540069400
def mw36 : ℤ := 7777211979380695992
def mw37 : ℤ := 92598361230901073111
def mw38 : ℤ := -223040774672198254963354077969450
def mw39 : ℤ := 111520387336099127481677038984725
def mw40 : ℤ := 7777194365386266441
def mw41 : ℤ := -223040475167049271610221216613850
def mw42 : ℤ := 111520237583524635805110608306925
def mw43 : ℤ := 7777169255463684369
def mw44 : ℤ := -446081955757303934274437662294050
def mw45 : ℤ := 223040977878651967137218831147025
def mw46 : ℤ := -446081549217945150400239657955350
def mw47 : ℤ := 223040774608972575200119828977675
def mw48 : ℤ := -446080950207647183693973935244150
def mw49 : ℤ := 223040475103823591846986967622075
def mw50 : ℤ := 5956959023686090160400
def mw51 : ℤ := 17498567132077889846175
def mw52 : ℤ := -1784247266926564868852814795055200
def mw53 : ℤ := 892123633463282434426407397527600
def mw54 : ℤ := 740731739450218517479
def mw55 : ℤ := -1784245640771781229275572582763300
def mw56 : ℤ := 892122820385890614637786291381650
def mw57 : ℤ := -1784243244740164713789883320852900
def mw58 : ℤ := 892121622370082356894941660426450
def mw59 : ℤ := -3568494532841564532429453964301700
def mw60 : ℤ := 1784247266420782266214726982150850
def mw61 : ℤ := -3568491280531997253274969539717900
def mw62 : ℤ := 1784245640265998626637484769858950
def mw63 : ℤ := -3568486488468764222303591015897100
def mw64 : ℤ := 1784243244234382111151795507948550
def mw65 : ℤ := 5956951319339393881200
def mw66 : ℤ := 17498544500559469526025
def mw67 : ℤ := -1784327812112049978158046305661600
def mw68 : ℤ := 892163906056024989079023152830800
def mw69 : ℤ := 740786885105199248513
def mw70 : ℤ := -1784326185954625254309038577320700
def mw71 : ℤ := 892163092977312627154519288660350
def mw72 : ℤ := -1784323789913448728294563262936700
def mw73 : ℤ := 892161894956724364147281631468350
def mw74 : ℤ := -3568655623212489086580509909151900
def mw75 : ℤ := 1784327811606244543290254954575950
def mw76 : ℤ := -3568652370897639638882494452470100
def mw77 : ℤ := 1784326185448819819441247226235050
def mw78 : ℤ := -3568647578815286586853543823702100
def mw79 : ℤ := 1784323789407643293426771911851050
def wb0 : Weights := [(0,mw0),(1,897581056),(3,107),(5,mw0),(8,2864709632),(9,mw0),(11,214)]
def wb0q : List (ℤ × Form) := [(mw0,PureShearRowTable.r0.form),(897581056,PureShearRowTable.r1.form),(107,PureShearRowTable.r3.form),(mw0,PureShearRowTable.r5.form),(2864709632,PureShearRowTable.r8.form),(mw0,PureShearRowTable.r9.form),(214,PureShearRowTable.r11.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(12,214),(13,-1580),(14,-107),(15,107),(16,107),(18,214)]
def wb1q : List (ℤ × Form) := [(214,PureShearRowTable.r12.form),(-1580,PureShearRowTable.r13.form),(-107,PureShearRowTable.r14.form),(107,PureShearRowTable.r15.form),(107,PureShearRowTable.r16.form),(214,PureShearRowTable.r18.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(26,1)]
def wb2q : List (ℤ × Form) := [(1,PureShearRowTable.r26.form)]
theorem wb2_scan_active0_0 : scanOk active0_0 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active0_0 : valid rows active0_0 wb2 = true := (scan_valid_pairs rows active0_0 wb2 wb2q wb2_scan_active0_0).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows active0_0 wb2 wb2q wb2_scan_active0_0).2
theorem wb2_scan_active0_1 : scanOk active0_1 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active0_1 : valid rows active0_1 wb2 = true := (scan_valid_pairs rows active0_1 wb2 wb2q wb2_scan_active0_1).1
def wb3 : Weights := [(0,mw0),(1,897581056),(3,106),(5,mw0),(8,2864709632),(9,mw0),(11,214)]
def wb3q : List (ℤ × Form) := [(mw0,PureShearRowTable.r0.form),(897581056,PureShearRowTable.r1.form),(106,PureShearRowTable.r3.form),(mw0,PureShearRowTable.r5.form),(2864709632,PureShearRowTable.r8.form),(mw0,PureShearRowTable.r9.form),(214,PureShearRowTable.r11.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(12,214),(13,-1580),(14,-106),(15,107),(16,107),(18,214)]
def wb4q : List (ℤ × Form) := [(214,PureShearRowTable.r12.form),(-1580,PureShearRowTable.r13.form),(-106,PureShearRowTable.r14.form),(107,PureShearRowTable.r15.form),(107,PureShearRowTable.r16.form),(214,PureShearRowTable.r18.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(35,1)]
def wb5q : List (ℤ × Form) := [(1,PureShearRowTable.r35.form)]
theorem wb5_scan_active1_0 : scanOk active1_0 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active1_0 : valid rows active1_0 wb5 = true := (scan_valid_pairs rows active1_0 wb5 wb5q wb5_scan_active1_0).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active1_0 wb5 wb5q wb5_scan_active1_0).2
theorem wb5_scan_active1_1 : scanOk active1_1 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active1_1 : valid rows active1_1 wb5 = true := (scan_valid_pairs rows active1_1 wb5 wb5q wb5_scan_active1_1).1

namespace case0_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_0 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    188816987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active0_0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case0_0
namespace case0_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_1 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    188816987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active0_1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case0_1
namespace case0_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_2 i = true → Holds x i
private def b0w : Weights := [(3,109755001869435137672),(4,45596026617485665200),(6,mw1),(8,mw2),(11,-132078080641501470795)]
private def b0wq : List (ℤ × Form) := [(109755001869435137672,PureShearRowTable.r3.form),(45596026617485665200,PureShearRowTable.r4.form),(mw1,PureShearRowTable.r6.form),(mw2,PureShearRowTable.r8.form),(-132078080641501470795,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_2 : scanOk active0_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_2 : valid rows active0_2 b0w = true := (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan_active0_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_2 b0w b0wq b0w_scan_active0_2).2
private def b1w : Weights := [(13,-813535398665473573650),(14,-132553036920078462600),(17,22798013308742832600),(18,128357571392228088900)]
private def b1wq : List (ℤ × Form) := [(-813535398665473573650,PureShearRowTable.r13.form),(-132553036920078462600,PureShearRowTable.r14.form),(22798013308742832600,PureShearRowTable.r17.form),(128357571392228088900,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_2 : scanOk active0_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_2 : valid rows active0_2 b1w = true := (scan_valid_pairs rows active0_2 b1w b1wq b1w_scan_active0_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_2 b1w b1wq b1w_scan_active0_2).2
private def b2w : Weights := [(26,599616832320304920),(29,22439505)]
private def b2wq : List (ℤ × Form) := [(599616832320304920,PureShearRowTable.r26.form),(22439505,PureShearRowTable.r29.form)]
private theorem b2w_scan_active0_2 : scanOk active0_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_2 : valid rows active0_2 b2w = true := (scan_valid_pairs rows active0_2 b2w b2wq b2w_scan_active0_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_2 b2w b2wq b2w_scan_active0_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_2 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    175609686683779281035878363 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_2, b1w_valid_active0_2, b2w_valid_active0_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_2
namespace case0_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_3 i = true → Holds x i
private def b0w : Weights := [(3,548774870134073059883),(4,227980335612039172800),(6,mw3),(8,mw4),(11,-660390365392790120550)]
private def b0wq : List (ℤ × Form) := [(548774870134073059883,PureShearRowTable.r3.form),(227980335612039172800,PureShearRowTable.r4.form),(mw3,PureShearRowTable.r6.form),(mw4,PureShearRowTable.r8.form),(-660390365392790120550,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_3 : scanOk active0_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_3 : valid rows active0_3 b0w = true := (scan_valid_pairs rows active0_3 b0w b0wq b0w_scan_active0_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_3 b0w b0wq b0w_scan_active0_3).2
private def b1w : Weights := [(13,-4067678531520015803325),(14,-662765146649691679275),(17,113990167806019586400),(18,641787820211626513425)]
private def b1wq : List (ℤ × Form) := [(-4067678531520015803325,PureShearRowTable.r13.form),(-662765146649691679275,PureShearRowTable.r14.form),(113990167806019586400,PureShearRowTable.r17.form),(641787820211626513425,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_3 : scanOk active0_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_3 : valid rows active0_3 b1w = true := (scan_valid_pairs rows active0_3 b1w b1wq b1w_scan_active0_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_3 b1w b1wq b1w_scan_active0_3).2
private def b2w : Weights := [(26,2998085062968128925),(30,mw5)]
private def b2wq : List (ℤ × Form) := [(2998085062968128925,PureShearRowTable.r26.form),(mw5,PureShearRowTable.r30.form)]
private theorem b2w_scan_active0_3 : scanOk active0_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_3 : valid rows active0_3 b2w = true := (scan_valid_pairs rows active0_3 b2w b2wq b2w_scan_active0_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_3 b2w b2wq b2w_scan_active0_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_3 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    878048110701577927983710092 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_3, b1w_valid_active0_3, b2w_valid_active0_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_3
namespace case0_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_4 i = true → Holds x i
private def b0w : Weights := [(3,182924992641260355073),(4,75993305836137016800),(6,mw6),(8,mw7),(11,-220130121797596706850)]
private def b0wq : List (ℤ × Form) := [(182924992641260355073,PureShearRowTable.r3.form),(75993305836137016800,PureShearRowTable.r4.form),(mw6,PureShearRowTable.r6.form),(mw7,PureShearRowTable.r8.form),(-220130121797596706850,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_4 : scanOk active0_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_4 : valid rows active0_4 b0w = true := (scan_valid_pairs rows active0_4 b0w b0wq b0w_scan_active0_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_4 b0w b0wq b0w_scan_active0_4).2
private def b1w : Weights := [(13,-1355893168085433482175),(14,-220921681795795418625),(17,37996652918068508400),(18,213929273403875504475)]
private def b1wq : List (ℤ × Form) := [(-1355893168085433482175,PureShearRowTable.r13.form),(-220921681795795418625,PureShearRowTable.r14.form),(37996652918068508400,PureShearRowTable.r17.form),(213929273403875504475,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_4 : scanOk active0_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_4 : valid rows active0_4 b1w = true := (scan_valid_pairs rows active0_4 b1w b1wq b1w_scan_active0_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_4 b1w b1wq b1w_scan_active0_4).2
private def b2w : Weights := [(26,999362033333471775),(31,37399175)]
private def b2wq : List (ℤ × Form) := [(999362033333471775,PureShearRowTable.r26.form),(37399175,PureShearRowTable.r31.form)]
private theorem b2w_scan_active0_4 : scanOk active0_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_4 : valid rows active0_4 b2w = true := (scan_valid_pairs rows active0_4 b2w b2wq b2w_scan_active0_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_4 b2w b2wq b2w_scan_active0_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_4 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    292682734580706794383110552 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_4, b1w_valid_active0_4, b2w_valid_active0_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_4
namespace case0_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_5 i = true → Holds x i
private def b0w : Weights := [(3,1097550018383227701527),(4,455960266045605103200),(6,mw8),(8,mw9),(11,-1320780806040611567025)]
private def b0wq : List (ℤ × Form) := [(1097550018383227701527,PureShearRowTable.r3.form),(455960266045605103200,PureShearRowTable.r4.form),(mw8,PureShearRowTable.r6.form),(mw9,PureShearRowTable.r8.form),(-1320780806040611567025,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_5 : scanOk active0_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_5 : valid rows active0_5 b0w = true := (scan_valid_pairs rows active0_5 b0w b0wq b0w_scan_active0_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_5 b0w b0wq b0w_scan_active0_5).2
private def b1w : Weights := [(13,-8135353984348598447550),(14,-1325530368825035114775),(17,227980133022802551600),(18,1283575713558424315425)]
private def b1wq : List (ℤ × Form) := [(-8135353984348598447550,PureShearRowTable.r13.form),(-1325530368825035114775,PureShearRowTable.r14.form),(227980133022802551600,PureShearRowTable.r17.form),(1283575713558424315425,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_5 : scanOk active0_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_5 : valid rows active0_5 b1w = true := (scan_valid_pairs rows active0_5 b1w b1wq b1w_scan_active0_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_5 b1w b1wq b1w_scan_active0_5).2
private def b2w : Weights := [(26,5996168321503309125),(32,mw5)]
private def b2wq : List (ℤ × Form) := [(5996168321503309125,PureShearRowTable.r26.form),(mw5,PureShearRowTable.r32.form)]
private theorem b2w_scan_active0_5 : scanOk active0_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_5 : valid rows active0_5 b2w = true := (scan_valid_pairs rows active0_5 b2w b2wq b2w_scan_active0_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_5 b2w b2wq b2w_scan_active0_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_5 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    1756096866339990139583593048 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_5, b1w_valid_active0_5, b2w_valid_active0_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_5
namespace case0_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_6 i = true → Holds x i
private def b0w : Weights := [(3,1097549739957022444573),(4,455960671094826796800),(6,mw10),(8,mw11),(11,-1320780730411177100175)]
private def b0wq : List (ℤ × Form) := [(1097549739957022444573,PureShearRowTable.r3.form),(455960671094826796800,PureShearRowTable.r4.form),(mw10,PureShearRowTable.r6.form),(mw11,PureShearRowTable.r8.form),(-1320780730411177100175,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_6 : scanOk active0_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_6 : valid rows active0_6 b0w = true := (scan_valid_pairs rows active0_6 b0w b0wq b0w_scan_active0_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_6 b0w b0wq b0w_scan_active0_6).2
private def b1w : Weights := [(13,-8135357060733894317700),(14,-1325530292923633847325),(17,227980335547413398400),(18,1283575640059396453275)]
private def b1wq : List (ℤ × Form) := [(-8135357060733894317700,PureShearRowTable.r13.form),(-1325530292923633847325,PureShearRowTable.r14.form),(227980335547413398400,PureShearRowTable.r17.form),(1283575640059396453275,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_6 : scanOk active0_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_6 : valid rows active0_6 b1w = true := (scan_valid_pairs rows active0_6 b1w b1wq b1w_scan_active0_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_6 b1w b1wq b1w_scan_active0_6).2
private def b2w : Weights := [(26,5996170124236517775),(33,mw5)]
private def b2wq : List (ℤ × Form) := [(5996170124236517775,PureShearRowTable.r26.form),(mw5,PureShearRowTable.r33.form)]
private theorem b2w_scan_active0_6 : scanOk active0_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_6 : valid rows active0_6 b2w = true := (scan_valid_pairs rows active0_6 b2w b2wq b2w_scan_active0_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_6 b2w b2wq b2w_scan_active0_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_6 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    1756096220905353185192229602 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_6, b1w_valid_active0_6, b2w_valid_active0_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_6
namespace case0_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0_7 i = true → Holds x i
private def b0w : Weights := [(3,73169997035762563683),(4,30397322325838036800),(6,184658530022884058532413440),(8,mw12),(11,-88052048694078473345)]
private def b0wq : List (ℤ × Form) := [(73169997035762563683,PureShearRowTable.r3.form),(30397322325838036800,PureShearRowTable.r4.form),(184658530022884058532413440,PureShearRowTable.r6.form),(mw12,PureShearRowTable.r8.form),(-88052048694078473345,PureShearRowTable.r11.form)]
private theorem b0w_scan_active0_7 : scanOk active0_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0_7 : valid rows active0_7 b0w = true := (scan_valid_pairs rows active0_7 b0w b0wq b0w_scan_active0_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0_7 b0w b0wq b0w_scan_active0_7).2
private def b1w : Weights := [(13,-542357267080430906940),(14,-88368672693268200035),(17,15198661162919018400),(18,85571709337293096885)]
private def b1wq : List (ℤ × Form) := [(-542357267080430906940,PureShearRowTable.r13.form),(-88368672693268200035,PureShearRowTable.r14.form),(15198661162919018400,PureShearRowTable.r17.form),(85571709337293096885,PureShearRowTable.r18.form)]
private theorem b1w_scan_active0_7 : scanOk active0_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0_7 : valid rows active0_7 b1w = true := (scan_valid_pairs rows active0_7 b1w b1wq b1w_scan_active0_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0_7 b1w b1wq b1w_scan_active0_7).2
private def b2w : Weights := [(26,399744813220072705),(34,7479835)]
private def b2wq : List (ℤ × Form) := [(399744813220072705,PureShearRowTable.r26.form),(7479835,PureShearRowTable.r34.form)]
private theorem b2w_scan_active0_7 : scanOk active0_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0_7 : valid rows active0_7 b2w = true := (scan_valid_pairs rows active0_7 b2w b2wq b2w_scan_active0_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0_7 b2w b2wq b2w_scan_active0_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0_7 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    117073093799095873034898182 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0_7, b1w_valid_active0_7, b2w_valid_active0_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0_7
namespace case1_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_0 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    188816988 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active1_0⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case1_0
namespace case1_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_1 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    188816988 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active1_1⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case1_1
namespace case1_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_2 i = true → Holds x i
private def b0w : Weights := [(3,109155385037114832752),(4,45596026617485665200),(6,mw1),(8,mw2),(11,-132078080641501470795)]
private def b0wq : List (ℤ × Form) := [(109155385037114832752,PureShearRowTable.r3.form),(45596026617485665200,PureShearRowTable.r4.form),(mw1,PureShearRowTable.r6.form),(mw2,PureShearRowTable.r8.form),(-132078080641501470795,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_2 : scanOk active1_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_2 : valid rows active1_2 b0w = true := (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan_active1_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_2 b0w b0wq b0w_scan_active1_2).2
private def b1w : Weights := [(13,-813535398665473573650),(14,-131953420087758157680),(17,22798013308742832600),(18,128357571392228088900)]
private def b1wq : List (ℤ × Form) := [(-813535398665473573650,PureShearRowTable.r13.form),(-131953420087758157680,PureShearRowTable.r14.form),(22798013308742832600,PureShearRowTable.r17.form),(128357571392228088900,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_2 : scanOk active1_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_2 : valid rows active1_2 b1w = true := (scan_valid_pairs rows active1_2 b1w b1wq b1w_scan_active1_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_2 b1w b1wq b1w_scan_active1_2).2
private def b2w : Weights := [(29,22439505),(35,599616832320304920)]
private def b2wq : List (ℤ × Form) := [(22439505,PureShearRowTable.r29.form),(599616832320304920,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_2 : scanOk active1_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_2 : valid rows active1_2 b2w = true := (scan_valid_pairs rows active1_2 b2w b2wq b2w_scan_active1_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_2 b2w b2wq b2w_scan_active1_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_2 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    175609687283396113356183283 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_2, b1w_valid_active1_2, b2w_valid_active1_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_2
namespace case1_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_3 i = true → Holds x i
private def b0w : Weights := [(3,545776785071104930958),(4,227980335612039172800),(6,mw3),(8,mw4),(11,-660390365392790120550)]
private def b0wq : List (ℤ × Form) := [(545776785071104930958,PureShearRowTable.r3.form),(227980335612039172800,PureShearRowTable.r4.form),(mw3,PureShearRowTable.r6.form),(mw4,PureShearRowTable.r8.form),(-660390365392790120550,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_3 : scanOk active1_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_3 : valid rows active1_3 b0w = true := (scan_valid_pairs rows active1_3 b0w b0wq b0w_scan_active1_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_3 b0w b0wq b0w_scan_active1_3).2
private def b1w : Weights := [(13,-4067678531520015803325),(14,-659767061586723550350),(17,113990167806019586400),(18,641787820211626513425)]
private def b1wq : List (ℤ × Form) := [(-4067678531520015803325,PureShearRowTable.r13.form),(-659767061586723550350,PureShearRowTable.r14.form),(113990167806019586400,PureShearRowTable.r17.form),(641787820211626513425,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_3 : scanOk active1_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_3 : valid rows active1_3 b1w = true := (scan_valid_pairs rows active1_3 b1w b1wq b1w_scan_active1_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_3 b1w b1wq b1w_scan_active1_3).2
private def b2w : Weights := [(30,mw5),(35,2998085062968128925)]
private def b2wq : List (ℤ × Form) := [(mw5,PureShearRowTable.r30.form),(2998085062968128925,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_3 : scanOk active1_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_3 : valid rows active1_3 b2w = true := (scan_valid_pairs rows active1_3 b2w b2wq b2w_scan_active1_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_3 b2w b2wq b2w_scan_active1_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_3 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    878048113699662990951839017 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_3, b1w_valid_active1_3, b2w_valid_active1_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_3
namespace case1_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_4 i = true → Holds x i
private def b0w : Weights := [(3,181925630607926883298),(4,75993305836137016800),(6,mw6),(8,mw7),(11,-220130121797596706850)]
private def b0wq : List (ℤ × Form) := [(181925630607926883298,PureShearRowTable.r3.form),(75993305836137016800,PureShearRowTable.r4.form),(mw6,PureShearRowTable.r6.form),(mw7,PureShearRowTable.r8.form),(-220130121797596706850,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_4 : scanOk active1_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_4 : valid rows active1_4 b0w = true := (scan_valid_pairs rows active1_4 b0w b0wq b0w_scan_active1_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_4 b0w b0wq b0w_scan_active1_4).2
private def b1w : Weights := [(13,-1355893168085433482175),(14,-219922319762461946850),(17,37996652918068508400),(18,213929273403875504475)]
private def b1wq : List (ℤ × Form) := [(-1355893168085433482175,PureShearRowTable.r13.form),(-219922319762461946850,PureShearRowTable.r14.form),(37996652918068508400,PureShearRowTable.r17.form),(213929273403875504475,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_4 : scanOk active1_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_4 : valid rows active1_4 b1w = true := (scan_valid_pairs rows active1_4 b1w b1wq b1w_scan_active1_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_4 b1w b1wq b1w_scan_active1_4).2
private def b2w : Weights := [(31,37399175),(35,999362033333471775)]
private def b2wq : List (ℤ × Form) := [(37399175,PureShearRowTable.r31.form),(999362033333471775,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_4 : scanOk active1_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_4 : valid rows active1_4 b2w = true := (scan_valid_pairs rows active1_4 b2w b2wq b2w_scan_active1_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_4 b2w b2wq b2w_scan_active1_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_4 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    292682735580068827716582327 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_4, b1w_valid_active1_4, b2w_valid_active1_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_4
namespace case1_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_5 i = true → Holds x i
private def b0w : Weights := [(3,1091553850061724392402),(4,455960266045605103200),(6,mw8),(8,mw9),(11,-1320780806040611567025)]
private def b0wq : List (ℤ × Form) := [(1091553850061724392402,PureShearRowTable.r3.form),(455960266045605103200,PureShearRowTable.r4.form),(mw8,PureShearRowTable.r6.form),(mw9,PureShearRowTable.r8.form),(-1320780806040611567025,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_5 : scanOk active1_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_5 : valid rows active1_5 b0w = true := (scan_valid_pairs rows active1_5 b0w b0wq b0w_scan_active1_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_5 b0w b0wq b0w_scan_active1_5).2
private def b1w : Weights := [(13,-8135353984348598447550),(14,-1319534200503531805650),(17,227980133022802551600),(18,1283575713558424315425)]
private def b1wq : List (ℤ × Form) := [(-8135353984348598447550,PureShearRowTable.r13.form),(-1319534200503531805650,PureShearRowTable.r14.form),(227980133022802551600,PureShearRowTable.r17.form),(1283575713558424315425,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_5 : scanOk active1_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_5 : valid rows active1_5 b1w = true := (scan_valid_pairs rows active1_5 b1w b1wq b1w_scan_active1_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_5 b1w b1wq b1w_scan_active1_5).2
private def b2w : Weights := [(32,mw5),(35,5996168321503309125)]
private def b2wq : List (ℤ × Form) := [(mw5,PureShearRowTable.r32.form),(5996168321503309125,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_5 : scanOk active1_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_5 : valid rows active1_5 b2w = true := (scan_valid_pairs rows active1_5 b2w b2wq b2w_scan_active1_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_5 b2w b2wq b2w_scan_active1_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_5 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    1756096872336158461086902173 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_5, b1w_valid_active1_5, b2w_valid_active1_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_5
namespace case1_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_6 i = true → Holds x i
private def b0w : Weights := [(3,1091553569832785926798),(4,455960671094826796800),(6,mw10),(8,mw11),(11,-1320780730411177100175)]
private def b0wq : List (ℤ × Form) := [(1091553569832785926798,PureShearRowTable.r3.form),(455960671094826796800,PureShearRowTable.r4.form),(mw10,PureShearRowTable.r6.form),(mw11,PureShearRowTable.r8.form),(-1320780730411177100175,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_6 : scanOk active1_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_6 : valid rows active1_6 b0w = true := (scan_valid_pairs rows active1_6 b0w b0wq b0w_scan_active1_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_6 b0w b0wq b0w_scan_active1_6).2
private def b1w : Weights := [(13,-8135357060733894317700),(14,-1319534122799397329550),(17,227980335547413398400),(18,1283575640059396453275)]
private def b1wq : List (ℤ × Form) := [(-8135357060733894317700,PureShearRowTable.r13.form),(-1319534122799397329550,PureShearRowTable.r14.form),(227980335547413398400,PureShearRowTable.r17.form),(1283575640059396453275,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_6 : scanOk active1_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_6 : valid rows active1_6 b1w = true := (scan_valid_pairs rows active1_6 b1w b1wq b1w_scan_active1_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_6 b1w b1wq b1w_scan_active1_6).2
private def b2w : Weights := [(33,mw5),(35,5996170124236517775)]
private def b2wq : List (ℤ × Form) := [(mw5,PureShearRowTable.r33.form),(5996170124236517775,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_6 : scanOk active1_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_6 : valid rows active1_6 b2w = true := (scan_valid_pairs rows active1_6 b2w b2wq b2w_scan_active1_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_6 b2w b2wq b2w_scan_active1_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_6 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    1756096226901523309428747377 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_6, b1w_valid_active1_6, b2w_valid_active1_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_6
namespace case1_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1_7 i = true → Holds x i
private def b0w : Weights := [(3,72770252222542490978),(4,30397322325838036800),(6,184658530022884058532413440),(8,mw12),(11,-88052048694078473345)]
private def b0wq : List (ℤ × Form) := [(72770252222542490978,PureShearRowTable.r3.form),(30397322325838036800,PureShearRowTable.r4.form),(184658530022884058532413440,PureShearRowTable.r6.form),(mw12,PureShearRowTable.r8.form),(-88052048694078473345,PureShearRowTable.r11.form)]
private theorem b0w_scan_active1_7 : scanOk active1_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1_7 : valid rows active1_7 b0w = true := (scan_valid_pairs rows active1_7 b0w b0wq b0w_scan_active1_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1_7 b0w b0wq b0w_scan_active1_7).2
private def b1w : Weights := [(13,-542357267080430906940),(14,-87968927880048127330),(17,15198661162919018400),(18,85571709337293096885)]
private def b1wq : List (ℤ × Form) := [(-542357267080430906940,PureShearRowTable.r13.form),(-87968927880048127330,PureShearRowTable.r14.form),(15198661162919018400,PureShearRowTable.r17.form),(85571709337293096885,PureShearRowTable.r18.form)]
private theorem b1w_scan_active1_7 : scanOk active1_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1_7 : valid rows active1_7 b1w = true := (scan_valid_pairs rows active1_7 b1w b1wq b1w_scan_active1_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1_7 b1w b1wq b1w_scan_active1_7).2
private def b2w : Weights := [(34,7479835),(35,399744813220072705)]
private def b2wq : List (ℤ × Form) := [(7479835,PureShearRowTable.r34.form),(399744813220072705,PureShearRowTable.r35.form)]
private theorem b2w_scan_active1_7 : scanOk active1_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1_7 : valid rows active1_7 b2w = true := (scan_valid_pairs rows active1_7 b2w b2wq b2w_scan_active1_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1_7 b2w b2wq b2w_scan_active1_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1_7 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    117073094198840686254970887 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1_7, b1w_valid_active1_7, b2w_valid_active1_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1_7
namespace case2_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_0 i = true → Holds x i
private def b0w : Weights := [(2,5956959061826420340000),(6,51695520164148614233178767360),(7,8002936754176714346766270464),(8,134912624848309443030966861824),(11,-24650344926904971233930)]
private def b0wq : List (ℤ × Form) := [(5956959061826420340000,PureShearRowTable.r2.form),(51695520164148614233178767360,PureShearRowTable.r6.form),(8002936754176714346766270464,PureShearRowTable.r7.form),(134912624848309443030966861824,PureShearRowTable.r8.form),(-24650344926904971233930,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_0 : scanOk active2_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_0 : valid rows active2_0 b0w = true := (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan_active2_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_0 b0w b0wq b0w_scan_active2_0).2
private def b1w : Weights := [(12,-3816097619140965627082),(13,-64331352638392182841762),(14,-23827858971322797260800),(17,mw13),(18,2109338361431195204646),(19,26806315778218891530000),(20,-5956959061826420340000),(21,mw13),(22,-5956959061826420340000),(23,mw13)]
private def b1wq : List (ℤ × Form) := [(-3816097619140965627082,PureShearRowTable.r12.form),(-64331352638392182841762,PureShearRowTable.r13.form),(-23827858971322797260800,PureShearRowTable.r14.form),(mw13,PureShearRowTable.r17.form),(2109338361431195204646,PureShearRowTable.r18.form),(26806315778218891530000,PureShearRowTable.r19.form),(-5956959061826420340000,PureShearRowTable.r20.form),(mw13,PureShearRowTable.r21.form),(-5956959061826420340000,PureShearRowTable.r22.form),(mw13,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_0 : scanOk active2_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_0 : valid rows active2_0 b1w = true := (scan_valid_pairs rows active2_0 b1w b1wq b1w_scan_active2_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_0 b1w b1wq b1w_scan_active2_0).2
private def b2w : Weights := [(24,29784795309132101700000),(25,mw13),(27,62051656894025211875)]
private def b2wq : List (ℤ × Form) := [(29784795309132101700000,PureShearRowTable.r24.form),(mw13,PureShearRowTable.r25.form),(62051656894025211875,PureShearRowTable.r27.form)]
private theorem b2w_scan_active2_0 : scanOk active2_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_0 : valid rows active2_0 b2w = true := (scan_valid_pairs rows active2_0 b2w b2wq b2w_scan_active2_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_0 b2w b2wq b2w_scan_active2_0).2
private def b3w : Weights := [(36,134217728)]
private def b3wq : List (ℤ × Form) := [(134217728,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_0 : scanOk active2_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_0 : valid rows active2_0 b3w = true := (scan_valid_pairs rows active2_0 b3w b3wq b3w_scan_active2_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_0 b3w b3wq b3w_scan_active2_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    336188058006552414556997589 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_0, b1w_valid_active2_0, b2w_valid_active2_0, b3w_valid_active2_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_0
namespace case2_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_1 i = true → Holds x i
private def b0w : Weights := [(2,17498567244115109748750),(6,152651889288107688135617413120),(7,23768380090576983475605209088),(8,396768147894106807051598430208),(11,-72790093082479328220185)]
private def b0wq : List (ℤ × Form) := [(17498567244115109748750,PureShearRowTable.r2.form),(152651889288107688135617413120,PureShearRowTable.r6.form),(23768380090576983475605209088,PureShearRowTable.r7.form),(396768147894106807051598430208,PureShearRowTable.r8.form),(-72790093082479328220185,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_1 : scanOk active2_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_1 : valid rows active2_1 b0w = true := (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan_active2_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_1 b0w b0wq b0w_scan_active2_1).2
private def b1w : Weights := [(12,-11333646817482463586619),(13,-189193796107343104863929),(14,-69994335728260716953600),(17,mw14),(18,6328037942193259395782),(19,78743552598517993869375),(20,-17498567244115109748750),(21,mw14),(22,-17498567244115109748750),(23,mw14)]
private def b1wq : List (ℤ × Form) := [(-11333646817482463586619,PureShearRowTable.r12.form),(-189193796107343104863929,PureShearRowTable.r13.form),(-69994335728260716953600,PureShearRowTable.r14.form),(mw14,PureShearRowTable.r17.form),(6328037942193259395782,PureShearRowTable.r18.form),(78743552598517993869375,PureShearRowTable.r19.form),(-17498567244115109748750,PureShearRowTable.r20.form),(mw14,PureShearRowTable.r21.form),(-17498567244115109748750,PureShearRowTable.r22.form),(mw14,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_1 : scanOk active2_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_1 : valid rows active2_1 b1w = true := (scan_valid_pairs rows active2_1 b1w b1wq b1w_scan_active2_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_1 b1w b1wq b1w_scan_active2_1).2
private def b2w : Weights := [(24,87492836220575548743750),(25,mw14),(28,186154970682075635625)]
private def b2wq : List (ℤ × Form) := [(87492836220575548743750,PureShearRowTable.r24.form),(mw14,PureShearRowTable.r25.form),(186154970682075635625,PureShearRowTable.r28.form)]
private theorem b2w_scan_active2_1 : scanOk active2_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_1 : valid rows active2_1 b2w = true := (scan_valid_pairs rows active2_1 b2w b2wq b2w_scan_active2_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_1 b2w b2wq b2w_scan_active2_1).2
private def b3w : Weights := [(36,395313151)]
private def b3wq : List (ℤ × Form) := [(395313151,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_1 : scanOk active2_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_1 : valid rows active2_1 b3w = true := (scan_valid_pairs rows active2_1 b3w b3wq b3w_scan_active2_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_1 b3w b3wq b3w_scan_active2_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    969537741274755726991910838 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_1, b1w_valid_active2_1, b2w_valid_active2_1, b3w_valid_active2_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_1
namespace case2_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_2 i = true → Holds x i
private def b0w : Weights := [(2,297374546391589344316398855084000),(6,1603130355886924409186895856246099804160),(8,5966657948422323472700558029463058644992),(10,48778873615384824664953538938027376640),(11,-764432123130285458177040031550455)]
private def b0wq : List (ℤ × Form) := [(297374546391589344316398855084000,PureShearRowTable.r2.form),(1603130355886924409186895856246099804160,PureShearRowTable.r6.form),(5966657948422323472700558029463058644992,PureShearRowTable.r8.form),(48778873615384824664953538938027376640,PureShearRowTable.r10.form),(-764432123130285458177040031550455,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_2 : scanOk active2_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_2 : valid rows active2_2 b0w = true := (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan_active2_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_2 b0w b0wq b0w_scan_active2_2).2
private def b1w : Weights := [(13,-2845124220095788704252509131175546),(14,-1189499319961308207065444992942080),(17,125427693720685178585509637322680),(18,209624935544499417158820363684),(19,1338185458762152049423794847878000),(20,mw15),(21,mw16),(22,mw15),(23,mw16)]
private def b1wq : List (ℤ × Form) := [(-2845124220095788704252509131175546,PureShearRowTable.r13.form),(-1189499319961308207065444992942080,PureShearRowTable.r14.form),(125427693720685178585509637322680,PureShearRowTable.r17.form),(209624935544499417158820363684,PureShearRowTable.r18.form),(1338185458762152049423794847878000,PureShearRowTable.r19.form),(mw15,PureShearRowTable.r20.form),(mw16,PureShearRowTable.r21.form),(mw15,PureShearRowTable.r22.form),(mw16,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_2 : scanOk active2_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_2 : valid rows active2_2 b1w = true := (scan_valid_pairs rows active2_2 b1w b1wq b1w_scan_active2_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_2 b1w b1wq b1w_scan_active2_2).2
private def b2w : Weights := [(24,1486872731957946721581994275420000),(25,mw16),(29,mw17)]
private def b2wq : List (ℤ × Form) := [(1486872731957946721581994275420000,PureShearRowTable.r24.form),(mw16,PureShearRowTable.r25.form),(mw17,PureShearRowTable.r29.form)]
private theorem b2w_scan_active2_2 : scanOk active2_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_2 : valid rows active2_2 b2w = true := (scan_valid_pairs rows active2_2 b2w b2wq b2w_scan_active2_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_2 b2w b2wq b2w_scan_active2_2).2
private def b3w : Weights := [(36,2592403993126898664)]
private def b3wq : List (ℤ × Form) := [(2592403993126898664,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_2 : scanOk active2_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_2 : valid rows active2_2 b3w = true := (scan_valid_pairs rows active2_2 b3w b3wq b3w_scan_active2_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_2 b3w b3wq b3w_scan_active2_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    106082799871255321876339684743944815 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_2, b1w_valid_active2_2, b2w_valid_active2_2, b3w_valid_active2_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_2
namespace case2_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_3 i = true → Holds x i
private def b0w : Weights := [(2,297374275365790335778894438199700),(6,1603128401089016529897035047271766425600),(8,5966652594915370847313173260901694832640),(10,48778355753595947204675173417580756992),(11,-764431191010006203602330707202800)]
private def b0wq : List (ℤ × Form) := [(297374275365790335778894438199700,PureShearRowTable.r2.form),(1603128401089016529897035047271766425600,PureShearRowTable.r6.form),(5966652594915370847313173260901694832640,PureShearRowTable.r8.form),(48778355753595947204675173417580756992,PureShearRowTable.r10.form),(-764431191010006203602330707202800,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_3 : scanOk active2_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_3 : valid rows active2_3 b0w = true := (scan_valid_pairs rows active2_3 b0w b0wq b0w_scan_active2_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_3 b0w b0wq b0w_scan_active2_3).2
private def b1w : Weights := [(13,-2845121667344746993691050177050445),(14,-1189498235857078290555048573272064),(17,125427805143529424631602688318304),(18,209372269860588132080567386855),(19,1338184239146056511005024971898650),(20,mw18),(21,mw19),(22,mw18),(23,mw19)]
private def b1wq : List (ℤ × Form) := [(-2845121667344746993691050177050445,PureShearRowTable.r13.form),(-1189498235857078290555048573272064,PureShearRowTable.r14.form),(125427805143529424631602688318304,PureShearRowTable.r17.form),(209372269860588132080567386855,PureShearRowTable.r18.form),(1338184239146056511005024971898650,PureShearRowTable.r19.form),(mw18,PureShearRowTable.r20.form),(mw19,PureShearRowTable.r21.form),(mw18,PureShearRowTable.r22.form),(mw19,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_3 : scanOk active2_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_3 : valid rows active2_3 b1w = true := (scan_valid_pairs rows active2_3 b1w b1wq b1w_scan_active2_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_3 b1w b1wq b1w_scan_active2_3).2
private def b2w : Weights := [(24,1486871376828951678894472190998500),(25,mw19),(30,mw17)]
private def b2wq : List (ℤ × Form) := [(1486871376828951678894472190998500,PureShearRowTable.r24.form),(mw19,PureShearRowTable.r25.form),(mw17,PureShearRowTable.r30.form)]
private theorem b2w_scan_active2_3 : scanOk active2_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_3 : valid rows active2_3 b2w = true := (scan_valid_pairs rows active2_3 b2w b2wq b2w_scan_active2_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_3 b2w b2wq b2w_scan_active2_3).2
private def b3w : Weights := [(36,2592398121795422147)]
private def b3wq : List (ℤ × Form) := [(2592398121795422147,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_3 : scanOk active2_3 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_3 : valid rows active2_3 b3w = true := (scan_valid_pairs rows active2_3 b3w b3wq b3w_scan_active2_3).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_3 b3w b3wq b3w_scan_active2_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_3 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    105377697579464103239814831438836807 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_3, b1w_valid_active2_3, b2w_valid_active2_3, b3w_valid_active2_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_3
namespace case2_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_4 i = true → Holds x i
private def b0w : Weights := [(2,297373876027185026396181631804500),(6,1603125793203720468027243524853787000832),(8,5966642684389164093262176862008101568512),(10,48778419420028620969639674995965689856),(11,-764429947473392709745046389033216)]
private def b0wq : List (ℤ × Form) := [(297373876027185026396181631804500,PureShearRowTable.r2.form),(1603125793203720468027243524853787000832,PureShearRowTable.r6.form),(5966642684389164093262176862008101568512,PureShearRowTable.r8.form),(48778419420028620969639674995965689856,PureShearRowTable.r10.form),(-764429947473392709745046389033216,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_4 : scanOk active2_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_4 : valid rows active2_4 b0w = true := (scan_valid_pairs rows active2_4 b0w b0wq b0w_scan_active2_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_4 b0w b0wq b0w_scan_active2_4).2
private def b1w : Weights := [(13,-2845116941637594267493332320217181),(14,-1189496638501133695685678375895040),(17,125427575115705940851575315358672),(18,209128103336152795182531844231),(19,1338182442122332618782817343120250),(20,mw20),(21,mw21),(22,mw20),(23,mw21)]
private def b1wq : List (ℤ × Form) := [(-2845116941637594267493332320217181,PureShearRowTable.r13.form),(-1189496638501133695685678375895040,PureShearRowTable.r14.form),(125427575115705940851575315358672,PureShearRowTable.r17.form),(209128103336152795182531844231,PureShearRowTable.r18.form),(1338182442122332618782817343120250,PureShearRowTable.r19.form),(mw20,PureShearRowTable.r20.form),(mw21,PureShearRowTable.r21.form),(mw20,PureShearRowTable.r22.form),(mw21,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_4 : scanOk active2_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_4 : valid rows active2_4 b1w = true := (scan_valid_pairs rows active2_4 b1w b1wq b1w_scan_active2_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_4 b1w b1wq b1w_scan_active2_4).2
private def b2w : Weights := [(24,1486869380135925131980908159022500),(25,mw21),(31,mw17)]
private def b2wq : List (ℤ × Form) := [(1486869380135925131980908159022500,PureShearRowTable.r24.form),(mw21,PureShearRowTable.r25.form),(mw17,PureShearRowTable.r31.form)]
private theorem b2w_scan_active2_4 : scanOk active2_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_4 : valid rows active2_4 b2w = true := (scan_valid_pairs rows active2_4 b2w b2wq b2w_scan_active2_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_4 b2w b2wq b2w_scan_active2_4).2
private def b3w : Weights := [(36,2592389751821228123)]
private def b3wq : List (ℤ × Form) := [(2592389751821228123,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_4 : scanOk active2_4 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_4 : valid rows active2_4 b3w = true := (scan_valid_pairs rows active2_4 b3w b3wq b3w_scan_active2_4).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_4 b3w b3wq b3w_scan_active2_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_4 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    105062915749458290856116615813852899 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_4, b1w_valid_active2_4, b2w_valid_active2_4, b3w_valid_active2_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_4
namespace case2_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_5 i = true → Holds x i
private def b0w : Weights := [(2,1784247277843753460022222676751100),(6,9618782132594899149416434042361362776064),(8,35799947680385688436229157976428897107968),(10,292673241609344439183821004025463046144),(11,-4586592737481545996387688656979257)]
private def b0wq : List (ℤ × Form) := [(1784247277843753460022222676751100,PureShearRowTable.r2.form),(9618782132594899149416434042361362776064,PureShearRowTable.r6.form),(35799947680385688436229157976428897107968,PureShearRowTable.r8.form),(292673241609344439183821004025463046144,PureShearRowTable.r10.form),(-4586592737481545996387688656979257,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_5 : scanOk active2_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_5 : valid rows active2_5 b0w = true := (scan_valid_pairs rows active2_5 b0w b0wq b0w_scan_active2_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_5 b0w b0wq b0w_scan_active2_5).2
private def b1w : Weights := [(13,-17070745315735668390383318889822434),(14,-7136995917744716889478624477970432),(17,752566162110780329185696202026128),(18,1257749612910361601998231813829),(19,8029112750296890570100002045379950),(20,mw22),(21,mw23),(22,mw22),(23,mw23)]
private def b1wq : List (ℤ × Form) := [(-17070745315735668390383318889822434,PureShearRowTable.r13.form),(-7136995917744716889478624477970432,PureShearRowTable.r14.form),(752566162110780329185696202026128,PureShearRowTable.r17.form),(1257749612910361601998231813829,PureShearRowTable.r18.form),(8029112750296890570100002045379950,PureShearRowTable.r19.form),(mw22,PureShearRowTable.r20.form),(mw23,PureShearRowTable.r21.form),(mw22,PureShearRowTable.r22.form),(mw23,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_5 : scanOk active2_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_5 : valid rows active2_5 b1w = true := (scan_valid_pairs rows active2_5 b1w b1wq b1w_scan_active2_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_5 b1w b1wq b1w_scan_active2_5).2
private def b2w : Weights := [(24,8921236389218767300111113383755500),(25,mw23),(32,mw25)]
private def b2wq : List (ℤ × Form) := [(8921236389218767300111113383755500,PureShearRowTable.r24.form),(mw23,PureShearRowTable.r25.form),(mw25,PureShearRowTable.r32.form)]
private theorem b2w_scan_active2_5 : scanOk active2_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_5 : valid rows active2_5 b2w = true := (scan_valid_pairs rows active2_5 b2w b2wq b2w_scan_active2_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_5 b2w b2wq b2w_scan_active2_5).2
private def b3w : Weights := [(36,mw24)]
private def b3wq : List (ℤ × Form) := [(mw24,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_5 : scanOk active2_5 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_5 : valid rows active2_5 b3w = true := (scan_valid_pairs rows active2_5 b3w b3wq b3w_scan_active2_5).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_5 b3w b3wq b3w_scan_active2_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_5 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    636496799046862676890497939196149441 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_5, b1w_valid_active2_5, b2w_valid_active2_5, b3w_valid_active2_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_5
namespace case2_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_6 i = true → Holds x i
private def b0w : Weights := [(2,1784245651688959408797196175445300),(6,9618770403807451873677269188515362504704),(8,35799915559343972683904849365060714233856),(10,292670134438611174422150810902783328256),(11,-4586587144759870468939432710893327)]
private def b0wq : List (ℤ × Form) := [(1784245651688959408797196175445300,PureShearRowTable.r2.form),(9618770403807451873677269188515362504704,PureShearRowTable.r6.form),(35799915559343972683904849365060714233856,PureShearRowTable.r8.form),(292670134438611174422150810902783328256,PureShearRowTable.r10.form),(-4586587144759870468939432710893327,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_6 : scanOk active2_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_6 : valid rows active2_6 b0w = true := (scan_valid_pairs rows active2_6 b0w b0wq b0w_scan_active2_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_6 b0w b0wq b0w_scan_active2_6).2
private def b1w : Weights := [(13,-17070729999229418127014565165071828),(14,-7136989413119337390416245959950336),(17,752566830647845805462254507999872),(18,1256233618806893891528713952855),(19,8029105432600317339587382789503850),(20,mw26),(21,mw27),(22,mw26),(23,mw27)]
private def b1wq : List (ℤ × Form) := [(-17070729999229418127014565165071828,PureShearRowTable.r13.form),(-7136989413119337390416245959950336,PureShearRowTable.r14.form),(752566830647845805462254507999872,PureShearRowTable.r17.form),(1256233618806893891528713952855,PureShearRowTable.r18.form),(8029105432600317339587382789503850,PureShearRowTable.r19.form),(mw26,PureShearRowTable.r20.form),(mw27,PureShearRowTable.r21.form),(mw26,PureShearRowTable.r22.form),(mw27,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_6 : scanOk active2_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_6 : valid rows active2_6 b1w = true := (scan_valid_pairs rows active2_6 b1w b1wq b1w_scan_active2_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_6 b1w b1wq b1w_scan_active2_6).2
private def b2w : Weights := [(24,8921228258444797043985980877226500),(25,mw27),(33,mw25)]
private def b2wq : List (ℤ × Form) := [(8921228258444797043985980877226500,PureShearRowTable.r24.form),(mw27,PureShearRowTable.r25.form),(mw25,PureShearRowTable.r33.form)]
private theorem b2w_scan_active2_6 : scanOk active2_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_6 : valid rows active2_6 b2w = true := (scan_valid_pairs rows active2_6 b2w b2wq b2w_scan_active2_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_6 b2w b2wq b2w_scan_active2_6).2
private def b3w : Weights := [(36,mw28)]
private def b3wq : List (ℤ × Form) := [(mw28,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_6 : scanOk active2_6 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_6 : valid rows active2_6 b3w = true := (scan_valid_pairs rows active2_6 b3w b3wq b3w_scan_active2_6).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_6 b3w b3wq b3w_scan_active2_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_6 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    632266185296115365071348819365501393 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_6, b1w_valid_active2_6, b2w_valid_active2_6, b3w_valid_active2_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_6
namespace case2_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_7 i = true → Holds x i
private def b0w : Weights := [(2,1784243255657327552500919337074100),(6,9618754756495675502458520054007485956096),(8,35799856096186732159598870971699154649088),(10,292670516437207217011937820373092925440),(11,-4586579683540189505795726801875823)]
private def b0wq : List (ℤ × Form) := [(1784243255657327552500919337074100,PureShearRowTable.r2.form),(9618754756495675502458520054007485956096,PureShearRowTable.r6.form),(35799856096186732159598870971699154649088,PureShearRowTable.r8.form),(292670516437207217011937820373092925440,PureShearRowTable.r10.form),(-4586579683540189505795726801875823,PureShearRowTable.r11.form)]
private theorem b0w_scan_active2_7 : scanOk active2_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2_7 : valid rows active2_7 b0w = true := (scan_valid_pairs rows active2_7 b0w b0wq b0w_scan_active2_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2_7 b0w b0wq b0w_scan_active2_7).2
private def b1w : Weights := [(13,-17070701644986501769828258024072244),(14,-7136979828983669821200024775688192),(17,752565450480904902782090270242080),(18,1254768619660281870140500697111),(19,8029094650457973986254137016833450),(20,mw29),(21,mw30),(22,mw29),(23,mw30)]
private def b1wq : List (ℤ × Form) := [(-17070701644986501769828258024072244,PureShearRowTable.r13.form),(-7136979828983669821200024775688192,PureShearRowTable.r14.form),(752565450480904902782090270242080,PureShearRowTable.r17.form),(1254768619660281870140500697111,PureShearRowTable.r18.form),(8029094650457973986254137016833450,PureShearRowTable.r19.form),(mw29,PureShearRowTable.r20.form),(mw30,PureShearRowTable.r21.form),(mw29,PureShearRowTable.r22.form),(mw30,PureShearRowTable.r23.form)]
private theorem b1w_scan_active2_7 : scanOk active2_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2_7 : valid rows active2_7 b1w = true := (scan_valid_pairs rows active2_7 b1w b1wq b1w_scan_active2_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2_7 b1w b1wq b1w_scan_active2_7).2
private def b2w : Weights := [(24,8921216278286637762504596685370500),(25,mw30),(34,mw25)]
private def b2wq : List (ℤ × Form) := [(8921216278286637762504596685370500,PureShearRowTable.r24.form),(mw30,PureShearRowTable.r25.form),(mw25,PureShearRowTable.r34.form)]
private theorem b2w_scan_active2_7 : scanOk active2_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2_7 : valid rows active2_7 b2w = true := (scan_valid_pairs rows active2_7 b2w b2wq b2w_scan_active2_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2_7 b2w b2wq b2w_scan_active2_7).2
private def b3w : Weights := [(36,mw31)]
private def b3wq : List (ℤ × Form) := [(mw31,PureShearRowTable.r36.form)]
private theorem b3w_scan_active2_7 : scanOk active2_7 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active2_7 : valid rows active2_7 b3w = true := (scan_valid_pairs rows active2_7 b3w b3wq b3w_scan_active2_7).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active2_7 b3w b3wq b3w_scan_active2_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_7 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    630377494316080490769159525615597945 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2_7, b1w_valid_active2_7, b2w_valid_active2_7, b3w_valid_active2_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case2_7
namespace case3_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_0 i = true → Holds x i
private def b0w : Weights := [(2,1489237839369931015200),(6,12924098642226758759693156352),(7,2000966916769631300959076352),(8,33731641299625044556631769088),(11,-6162690468896273975226)]
private def b0wq : List (ℤ × Form) := [(1489237839369931015200,PureShearRowTable.r2.form),(12924098642226758759693156352,PureShearRowTable.r6.form),(2000966916769631300959076352,PureShearRowTable.r7.form),(33731641299625044556631769088,PureShearRowTable.r8.form),(-6162690468896273975226,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_0 : scanOk active3_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_0 : valid rows active3_0 b0w = true := (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan_active3_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_0 b0w b0wq b0w_scan_active3_0).2
private def b1w : Weights := [(12,-954135378250899935226),(13,-16084499978840372350994),(14,-5956957038476655591424),(17,mw32),(18,527221701120368377206),(19,6701570277164689568400),(20,-1489237839369931015200),(21,mw32),(22,-1489237839369931015200),(23,mw32)]
private def b1wq : List (ℤ × Form) := [(-954135378250899935226,PureShearRowTable.r12.form),(-16084499978840372350994,PureShearRowTable.r13.form),(-5956957038476655591424,PureShearRowTable.r14.form),(mw32,PureShearRowTable.r17.form),(527221701120368377206,PureShearRowTable.r18.form),(6701570277164689568400,PureShearRowTable.r19.form),(-1489237839369931015200,PureShearRowTable.r20.form),(mw32,PureShearRowTable.r21.form),(-1489237839369931015200,PureShearRowTable.r22.form),(mw32,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_0 : scanOk active3_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_0 : valid rows active3_0 b1w = true := (scan_valid_pairs rows active3_0 b1w b1wq b1w_scan_active3_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_0 b1w b1wq b1w_scan_active3_0).2
private def b2w : Weights := [(24,7446189196849655076000),(25,mw32),(27,15512894160103448075)]
private def b2wq : List (ℤ × Form) := [(7446189196849655076000,PureShearRowTable.r24.form),(mw32,PureShearRowTable.r25.form),(15512894160103448075,PureShearRowTable.r27.form)]
private theorem b2w_scan_active3_0 : scanOk active3_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_0 : valid rows active3_0 b2w = true := (scan_valid_pairs rows active3_0 b2w b2wq b2w_scan_active3_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_0 b2w b2wq b2w_scan_active3_0).2
private def b3w : Weights := [(37,134217728)]
private def b3wq : List (ℤ × Form) := [(134217728,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_0 : scanOk active3_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_0 : valid rows active3_0 b3w = true := (scan_valid_pairs rows active3_0 b3w b3wq b3w_scan_active3_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_0 b3w b3wq b3w_scan_active3_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    84352210324244784739323373 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_0, b1w_valid_active3_0, b2w_valid_active3_0, b3w_valid_active3_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_0
namespace case3_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_1 i = true → Holds x i
private def b0w : Weights := [(2,4374636153149172357150),(6,38163616043956304818139561984),(7,5942780416222740971975081984),(8,99202301836732422178205597696),(11,-18197830221155311974592)]
private def b0wq : List (ℤ × Form) := [(4374636153149172357150,PureShearRowTable.r2.form),(38163616043956304818139561984,PureShearRowTable.r6.form),(5942780416222740971975081984,PureShearRowTable.r7.form),(99202301836732422178205597696,PureShearRowTable.r8.form),(-18197830221155311974592,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_1 : scanOk active3_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_1 : valid rows active3_1 b0w = true := (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan_active3_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_1 b0w b0wq b0w_scan_active3_1).2
private def b1w : Weights := [(12,-2833738525496836172092),(13,-47303343695036135758498),(14,-17498561300525175799808),(17,mw33),(18,1581676954161641877977),(19,19685862689171275607175),(20,-4374636153149172357150),(21,mw33),(22,-4374636153149172357150),(23,mw33)]
private def b1wq : List (ℤ × Form) := [(-2833738525496836172092,PureShearRowTable.r12.form),(-47303343695036135758498,PureShearRowTable.r13.form),(-17498561300525175799808,PureShearRowTable.r14.form),(mw33,PureShearRowTable.r17.form),(1581676954161641877977,PureShearRowTable.r18.form),(19685862689171275607175,PureShearRowTable.r19.form),(-4374636153149172357150,PureShearRowTable.r20.form),(mw33,PureShearRowTable.r21.form),(-4374636153149172357150,PureShearRowTable.r22.form),(mw33,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_1 : scanOk active3_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_1 : valid rows active3_1 b1w = true := (scan_valid_pairs rows active3_1 b1w b1wq b1w_scan_active3_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_1 b1w b1wq b1w_scan_active3_1).2
private def b2w : Weights := [(24,21873180765745861785750),(25,mw33),(28,46538682480310344225)]
private def b2wq : List (ℤ × Form) := [(21873180765745861785750,PureShearRowTable.r24.form),(mw33,PureShearRowTable.r25.form),(46538682480310344225,PureShearRowTable.r28.form)]
private theorem b2w_scan_active3_1 : scanOk active3_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_1 : valid rows active3_1 b2w = true := (scan_valid_pairs rows active3_1 b2w b2wq b2w_scan_active3_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_1 b2w b2wq b2w_scan_active3_1).2
private def b3w : Weights := [(37,395313151)]
private def b3wq : List (ℤ × Form) := [(395313151,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_1 : scanOk active3_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_1 : valid rows active3_1 b3w = true := (scan_valid_pairs rows active3_1 b3w b3wq b3w_scan_active3_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_1 b3w b3wq b3w_scan_active3_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    243283339061668008101861891 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_1, b1w_valid_active3_1, b2w_valid_active3_1, b3w_valid_active3_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_1
namespace case3_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_2 i = true → Holds x i
private def b0w : Weights := [(2,223040977941877646900453080138800),(6,1202389339416392457018097774623822184448),(8,4475397621651141194958537417818795671552),(10,36580025367296814921244819353617039360),(11,-573343915661045292386101615249549)]
private def b0wq : List (ℤ × Form) := [(223040977941877646900453080138800,PureShearRowTable.r2.form),(1202389339416392457018097774623822184448,PureShearRowTable.r6.form),(4475397621651141194958537417818795671552,PureShearRowTable.r8.form),(36580025367296814921244819353617039360,PureShearRowTable.r10.form),(-573343915661045292386101615249549,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_2 : scanOk active3_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_2 : valid rows active3_2 b0w = true := (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan_active3_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_2 b0w b0wq b0w_scan_active3_2).2
private def b1w : Weights := [(13,-2134035883737154576758640965375326),(14,-892164762602130683933107270189056),(17,94077773627798786427996001055720),(18,150729046269806844810450921828),(19,1003684400738449411052038860624600),(20,mw34),(21,mw35),(22,mw34),(23,mw35)]
private def b1wq : List (ℤ × Form) := [(-2134035883737154576758640965375326,PureShearRowTable.r13.form),(-892164762602130683933107270189056,PureShearRowTable.r14.form),(94077773627798786427996001055720,PureShearRowTable.r17.form),(150729046269806844810450921828,PureShearRowTable.r18.form),(1003684400738449411052038860624600,PureShearRowTable.r19.form),(mw34,PureShearRowTable.r20.form),(mw35,PureShearRowTable.r21.form),(mw34,PureShearRowTable.r22.form),(mw35,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_2 : scanOk active3_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_2 : valid rows active3_2 b1w = true := (scan_valid_pairs rows active3_2 b1w b1wq b1w_scan_active3_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_2 b1w b1wq b1w_scan_active3_2).2
private def b2w : Weights := [(24,1115204889709388234502265400694000),(25,mw35),(29,mw37)]
private def b2wq : List (ℤ × Form) := [(1115204889709388234502265400694000,PureShearRowTable.r24.form),(mw35,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r29.form)]
private theorem b2w_scan_active3_2 : scanOk active3_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_2 : valid rows active3_2 b2w = true := (scan_valid_pairs rows active3_2 b2w b2wq b2w_scan_active3_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_2 b2w b2wq b2w_scan_active3_2).2
private def b3w : Weights := [(37,mw36)]
private def b3wq : List (ℤ × Form) := [(mw36,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_2 : scanOk active3_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_2 : valid rows active3_2 b3w = true := (scan_valid_pairs rows active3_2 b3w b3wq b3w_scan_active3_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_2 b3w b3wq b3w_scan_active3_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    97454876216413113227952746986376029 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_2, b1w_valid_active3_2, b2w_valid_active3_2, b3w_valid_active3_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_2
namespace case3_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_3 i = true → Holds x i
private def b0w : Weights := [(2,223040774672198254963354077969450),(6,1202387873317388139170617839456022953984),(8,4475393606061189545983848029211687124992),(10,36579636957561831630884289368836538368),(11,-573343216570562429032620353439342)]
private def b0wq : List (ℤ × Form) := [(223040774672198254963354077969450,PureShearRowTable.r2.form),(1202387873317388139170617839456022953984,PureShearRowTable.r6.form),(4475393606061189545983848029211687124992,PureShearRowTable.r8.form),(36579636957561831630884289368836538368,PureShearRowTable.r10.form),(-573343216570562429032620353439342,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_3 : scanOk active3_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_3 : valid rows active3_3 b0w = true := (scan_valid_pairs rows active3_3 b0w b0wq b0w_scan_active3_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_3 b0w b0wq b0w_scan_active3_3).2
private def b1w : Weights := [(13,-2134033968954653523437427534681171),(14,-892163949522637703155058877661184),(17,94077857201153338320526922365216),(18,150539547623537415766862868786),(19,1003683486024892147335093350862525),(20,mw38),(21,mw39),(22,mw38),(23,mw39)]
private def b1wq : List (ℤ × Form) := [(-2134033968954653523437427534681171,PureShearRowTable.r13.form),(-892163949522637703155058877661184,PureShearRowTable.r14.form),(94077857201153338320526922365216,PureShearRowTable.r17.form),(150539547623537415766862868786,PureShearRowTable.r18.form),(1003683486024892147335093350862525,PureShearRowTable.r19.form),(mw38,PureShearRowTable.r20.form),(mw39,PureShearRowTable.r21.form),(mw38,PureShearRowTable.r22.form),(mw39,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_3 : scanOk active3_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_3 : valid rows active3_3 b1w = true := (scan_valid_pairs rows active3_3 b1w b1wq b1w_scan_active3_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_3 b1w b1wq b1w_scan_active3_3).2
private def b2w : Weights := [(24,1115203873360991274816770389847250),(25,mw39),(30,mw37)]
private def b2wq : List (ℤ × Form) := [(1115203873360991274816770389847250,PureShearRowTable.r24.form),(mw39,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r30.form)]
private theorem b2w_scan_active3_3 : scanOk active3_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_3 : valid rows active3_3 b2w = true := (scan_valid_pairs rows active3_3 b2w b2wq b2w_scan_active3_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_3 b2w b2wq b2w_scan_active3_3).2
private def b3w : Weights := [(37,mw40)]
private def b3wq : List (ℤ × Form) := [(mw40,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_3 : scanOk active3_3 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_3 : valid rows active3_3 b3w = true := (scan_valid_pairs rows active3_3 b3w b3wq b3w_scan_active3_3).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_3 b3w b3wq b3w_scan_active3_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_3 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    96925969617198425482957334318596790 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_3, b1w_valid_active3_3, b2w_valid_active3_3, b3w_valid_active3_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_3
namespace case3_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_4 i = true → Holds x i
private def b0w : Weights := [(2,223040475167049271610221216613850),(6,1202385917412582598384601460283155677184),(8,4475386172383913263035145751830500212736),(10,36579684733068591473195971491894657024),(11,-573342283922473239128399591580942)]
private def b0wq : List (ℤ × Form) := [(223040475167049271610221216613850,PureShearRowTable.r2.form),(1202385917412582598384601460283155677184,PureShearRowTable.r6.form),(4475386172383913263035145751830500212736,PureShearRowTable.r8.form),(36579684733068591473195971491894657024,PureShearRowTable.r10.form),(-573342283922473239128399591580942,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_4 : scanOk active3_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_4 : valid rows active3_4 b0w = true := (scan_valid_pairs rows active3_4 b0w b0wq b0w_scan_active3_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_4 b0w b0wq b0w_scan_active3_4).2
private def b1w : Weights := [(13,-2134030424301106101529667735972643),(14,-892162751500899247180065603059712),(17,94077684667441971566564250440688),(18,150356430087651808077675378618),(19,1003682138251721722245995474762325),(20,mw41),(21,mw42),(22,mw41),(23,mw42)]
private def b1wq : List (ℤ × Form) := [(-2134030424301106101529667735972643,PureShearRowTable.r13.form),(-892162751500899247180065603059712,PureShearRowTable.r14.form),(94077684667441971566564250440688,PureShearRowTable.r17.form),(150356430087651808077675378618,PureShearRowTable.r18.form),(1003682138251721722245995474762325,PureShearRowTable.r19.form),(mw41,PureShearRowTable.r20.form),(mw42,PureShearRowTable.r21.form),(mw41,PureShearRowTable.r22.form),(mw42,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_4 : scanOk active3_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_4 : valid rows active3_4 b1w = true := (scan_valid_pairs rows active3_4 b1w b1wq b1w_scan_active3_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_4 b1w b1wq b1w_scan_active3_4).2
private def b2w : Weights := [(24,1115202375835246358051106083069250),(25,mw42),(31,mw37)]
private def b2wq : List (ℤ × Form) := [(1115202375835246358051106083069250,PureShearRowTable.r24.form),(mw42,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r31.form)]
private theorem b2w_scan_active3_4 : scanOk active3_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_4 : valid rows active3_4 b2w = true := (scan_valid_pairs rows active3_4 b2w b2wq b2w_scan_active3_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_4 b2w b2wq b2w_scan_active3_4).2
private def b3w : Weights := [(37,mw43)]
private def b3wq : List (ℤ × Form) := [(mw43,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_4 : scanOk active3_4 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_4 : valid rows active3_4 b3w = true := (scan_valid_pairs rows active3_4 b3w b3wq b3w_scan_active3_4).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_4 b3w b3wq b3w_scan_active3_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_4 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    96689807918194100251298581336267954 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_4, b1w_valid_active3_4, b2w_valid_active3_4, b3w_valid_active3_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_4
namespace case3_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_5 i = true → Holds x i
private def b0w : Weights := [(2,446081955757303934274437662294050),(6,2404778678151099518408365496178239864832),(8,8950795240764990154319270643401662398464),(10,73160050713854844024076835797117960192),(11,-1146687830997037657932455776299591)]
private def b0wq : List (ℤ × Form) := [(446081955757303934274437662294050,PureShearRowTable.r2.form),(2404778678151099518408365496178239864832,PureShearRowTable.r6.form),(8950795240764990154319270643401662398464,PureShearRowTable.r8.form),(73160050713854844024076835797117960192,PureShearRowTable.r10.form),(-1146687830997037657932455776299591,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_5 : scanOk active3_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_5 : valid rows active3_5 b0w = true := (scan_valid_pairs rows active3_5 b0w b0wq b0w_scan_active3_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_5 b0w b0wq b0w_scan_active3_5).2
private def b1w : Weights := [(13,-4268071766264433934363971063328582),(14,-1784329524698455447386225100455936),(17,188155547202260916786992983999504),(18,301458092454134223935748369942),(19,2007368800907867704234969480323225),(20,mw44),(21,mw45),(22,mw44),(23,mw45)]
private def b1wq : List (ℤ × Form) := [(-4268071766264433934363971063328582,PureShearRowTable.r13.form),(-1784329524698455447386225100455936,PureShearRowTable.r14.form),(188155547202260916786992983999504,PureShearRowTable.r17.form),(301458092454134223935748369942,PureShearRowTable.r18.form),(2007368800907867704234969480323225,PureShearRowTable.r19.form),(mw44,PureShearRowTable.r20.form),(mw45,PureShearRowTable.r21.form),(mw44,PureShearRowTable.r22.form),(mw45,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_5 : scanOk active3_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_5 : valid rows active3_5 b1w = true := (scan_valid_pairs rows active3_5 b1w b1wq b1w_scan_active3_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_5 b1w b1wq b1w_scan_active3_5).2
private def b2w : Weights := [(24,2230409778786519671372188311470250),(25,mw45),(32,mw37)]
private def b2wq : List (ℤ × Form) := [(2230409778786519671372188311470250,PureShearRowTable.r24.form),(mw45,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r32.form)]
private theorem b2w_scan_active3_5 : scanOk active3_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_5 : valid rows active3_5 b2w = true := (scan_valid_pairs rows active3_5 b2w b2wq b2w_scan_active3_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_5 b2w b2wq b2w_scan_active3_5).2
private def b3w : Weights := [(37,mw24)]
private def b3wq : List (ℤ × Form) := [(mw24,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_5 : scanOk active3_5 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_5 : valid rows active3_5 b3w = true := (scan_valid_pairs rows active3_5 b3w b3wq b3w_scan_active3_5).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_5 b3w b3wq b3w_scan_active3_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_5 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    194909752377514733195436973934410278 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_5, b1w_valid_active3_5, b2w_valid_active3_5, b3w_valid_active3_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_5
namespace case3_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_6 i = true → Holds x i
private def b0w : Weights := [(2,446081549217945150400239657955350),(6,2404775745953090882713405625842641403904),(8,8950787209585086856369891866187445305344),(10,73159273894384877443355775827556958208),(11,-1146686432816071931225493252679177)]
private def b0wq : List (ℤ × Form) := [(446081549217945150400239657955350,PureShearRowTable.r2.form),(2404775745953090882713405625842641403904,PureShearRowTable.r6.form),(8950787209585086856369891866187445305344,PureShearRowTable.r8.form),(73159273894384877443355775827556958208,PureShearRowTable.r10.form),(-1146686432816071931225493252679177,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_6 : scanOk active3_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_6 : valid rows active3_6 b0w = true := (scan_valid_pairs rows active3_6 b0w b0wq b0w_scan_active3_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_6 b0w b0wq b0w_scan_active3_6).2
private def b1w : Weights := [(13,-4268067936699431827721544201940272),(14,-1784327898539469485830128315400192),(17,188155714348970020572054826618496),(18,301079095161595365848572263858),(19,2007366971480753176801078460799075),(20,mw46),(21,mw47),(22,mw46),(23,mw47)]
private def b1wq : List (ℤ × Form) := [(-4268067936699431827721544201940272,PureShearRowTable.r13.form),(-1784327898539469485830128315400192,PureShearRowTable.r14.form),(188155714348970020572054826618496,PureShearRowTable.r17.form),(301079095161595365848572263858,PureShearRowTable.r18.form),(2007366971480753176801078460799075,PureShearRowTable.r19.form),(mw46,PureShearRowTable.r20.form),(mw47,PureShearRowTable.r21.form),(mw46,PureShearRowTable.r22.form),(mw47,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_6 : scanOk active3_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_6 : valid rows active3_6 b1w = true := (scan_valid_pairs rows active3_6 b1w b1wq b1w_scan_active3_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_6 b1w b1wq b1w_scan_active3_6).2
private def b2w : Weights := [(24,2230407746089725752001198289776750),(25,mw47),(33,mw37)]
private def b2wq : List (ℤ × Form) := [(2230407746089725752001198289776750,PureShearRowTable.r24.form),(mw47,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r33.form)]
private theorem b2w_scan_active3_6 : scanOk active3_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_6 : valid rows active3_6 b2w = true := (scan_valid_pairs rows active3_6 b2w b2wq b2w_scan_active3_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_6 b2w b2wq b2w_scan_active3_6).2
private def b3w : Weights := [(37,mw28)]
private def b3wq : List (ℤ × Form) := [(mw28,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_6 : scanOk active3_6 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_6 : valid rows active3_6 b3w = true := (scan_valid_pairs rows active3_6 b3w b3wq b3w_scan_active3_6).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_6 b3w b3wq b3w_scan_active3_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_6 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    193851939179085357705446148598851800 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_6, b1w_valid_active3_6, b2w_valid_active3_6, b3w_valid_active3_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_6
namespace case3_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_7 i = true → Holds x i
private def b0w : Weights := [(2,446080950207647183693973935244150),(6,2404771834143479801141372867496906850304),(8,8950772342230534290472487311425071480832),(10,73159369445398397127979140073673195520),(11,-1146684567519893551417051728962377)]
private def b0wq : List (ℤ × Form) := [(446080950207647183693973935244150,PureShearRowTable.r2.form),(2404771834143479801141372867496906850304,PureShearRowTable.r6.form),(8950772342230534290472487311425071480832,PureShearRowTable.r8.form),(73159369445398397127979140073673195520,PureShearRowTable.r10.form),(-1146684567519893551417051728962377,PureShearRowTable.r11.form)]
private theorem b0w_scan_active3_7 : scanOk active3_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3_7 : valid rows active3_7 b0w = true := (scan_valid_pairs rows active3_7 b0w b0wq b0w_scan_active3_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3_7 b0w b0wq b0w_scan_active3_7).2
private def b1w : Weights := [(13,-4268060847392336983906024604523216),(14,-1784325502495992573880141766197248),(17,188155369281547287064129482769440),(18,300712860089824150470197283522),(19,2007364275934412326622882708598675),(20,mw48),(21,mw49),(22,mw48),(23,mw49)]
private def b1wq : List (ℤ × Form) := [(-4268060847392336983906024604523216,PureShearRowTable.r13.form),(-1784325502495992573880141766197248,PureShearRowTable.r14.form),(188155369281547287064129482769440,PureShearRowTable.r17.form),(300712860089824150470197283522,PureShearRowTable.r18.form),(2007364275934412326622882708598675,PureShearRowTable.r19.form),(mw48,PureShearRowTable.r20.form),(mw49,PureShearRowTable.r21.form),(mw48,PureShearRowTable.r22.form),(mw49,PureShearRowTable.r23.form)]
private theorem b1w_scan_active3_7 : scanOk active3_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3_7 : valid rows active3_7 b1w = true := (scan_valid_pairs rows active3_7 b1w b1wq b1w_scan_active3_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3_7 b1w b1wq b1w_scan_active3_7).2
private def b2w : Weights := [(24,2230404751038235918469869676220750),(25,mw49),(34,mw37)]
private def b2wq : List (ℤ × Form) := [(2230404751038235918469869676220750,PureShearRowTable.r24.form),(mw49,PureShearRowTable.r25.form),(mw37,PureShearRowTable.r34.form)]
private theorem b2w_scan_active3_7 : scanOk active3_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3_7 : valid rows active3_7 b2w = true := (scan_valid_pairs rows active3_7 b2w b2wq b2w_scan_active3_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3_7 b2w b2wq b2w_scan_active3_7).2
private def b3w : Weights := [(37,mw31)]
private def b3wq : List (ℤ × Form) := [(mw31,PureShearRowTable.r37.form)]
private theorem b3w_scan_active3_7 : scanOk active3_7 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active3_7 : valid rows active3_7 b3w = true := (scan_valid_pairs rows active3_7 b3w b3wq b3w_scan_active3_7).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active3_7 b3w b3wq b3w_scan_active3_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_7 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    193379615781076707242128642634194128 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3_7, b1w_valid_active3_7, b2w_valid_active3_7, b3w_valid_active3_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case3_7
namespace case4_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_0 i = true → Holds x i
private def b0w : Weights := [(2,11913918047372180320800),(6,103391039666352029810005377024),(7,16005873405894798255511830528),(8,269825247968980798303807471616),(11,-49300689538169875054362)]
private def b0wq : List (ℤ × Form) := [(11913918047372180320800,PureShearRowTable.r2.form),(103391039666352029810005377024,PureShearRowTable.r6.form),(16005873405894798255511830528,PureShearRowTable.r7.form),(269825247968980798303807471616,PureShearRowTable.r8.form),(-49300689538169875054362,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_0 : scanOk active4_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_0 : valid rows active4_0 b0w = true := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).2
private def b1w : Weights := [(12,-7632195189425849082714),(13,-128662704452982329513458),(14,-47655717637522662096896),(17,mw50),(18,4218676695846323198742),(19,53612631213174811443600),(20,-11913918047372180320800),(21,mw50),(22,-11913918047372180320800),(23,mw50)]
private def b1wq : List (ℤ × Form) := [(-7632195189425849082714,PureShearRowTable.r12.form),(-128662704452982329513458,PureShearRowTable.r13.form),(-47655717637522662096896,PureShearRowTable.r14.form),(mw50,PureShearRowTable.r17.form),(4218676695846323198742,PureShearRowTable.r18.form),(53612631213174811443600,PureShearRowTable.r19.form),(-11913918047372180320800,PureShearRowTable.r20.form),(mw50,PureShearRowTable.r21.form),(-11913918047372180320800,PureShearRowTable.r22.form),(mw50,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_0 : scanOk active4_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_0 : valid rows active4_0 b1w = true := (scan_valid_pairs rows active4_0 b1w b1wq b1w_scan_active4_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_0 b1w b1wq b1w_scan_active4_0).2
private def b2w : Weights := [(24,59569590236860901604000),(25,mw50),(27,124103312993460211675)]
private def b2wq : List (ℤ × Form) := [(59569590236860901604000,PureShearRowTable.r24.form),(mw50,PureShearRowTable.r25.form),(124103312993460211675,PureShearRowTable.r27.form)]
private theorem b2w_scan_active4_0 : scanOk active4_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_0 : valid rows active4_0 b2w = true := (scan_valid_pairs rows active4_0 b2w b2wq b2w_scan_active4_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_0 b2w b2wq b2w_scan_active4_0).2
private def b3w : Weights := [(38,134217728)]
private def b3wq : List (ℤ × Form) := [(134217728,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_0 : scanOk active4_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_0 : valid rows active4_0 b3w = true := (scan_valid_pairs rows active4_0 b3w b3wq b3w_scan_active4_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_0 b3w b3wq b3w_scan_active4_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    672376111665663944423366813 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_0, b1w_valid_active4_0, b2w_valid_active4_0, b3w_valid_active4_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_0
namespace case4_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_1 i = true → Holds x i
private def b0w : Weights := [(2,34997134264155779692350),(6,305303776621554754965584478208),(7,47536759876855686727494270976),(8,793536290707356359700326121472),(11,-145580185232903840525429)]
private def b0wq : List (ℤ × Form) := [(34997134264155779692350,PureShearRowTable.r2.form),(305303776621554754965584478208,PureShearRowTable.r6.form),(47536759876855686727494270976,PureShearRowTable.r7.form),(793536290707356359700326121472,PureShearRowTable.r8.form),(-145580185232903840525429,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_1 : scanOk active4_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_1 : valid rows active4_1 b0w = true := (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan_active4_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_1 b0w b0wq b0w_scan_active4_1).2
private def b1w : Weights := [(12,-22667293489864199985263),(13,-378387589791944675302661),(14,-139988670560222819909632),(17,mw51),(18,12656075803338317159914),(19,157487104188701008615575),(20,-34997134264155779692350),(21,mw51),(22,-34997134264155779692350),(23,mw51)]
private def b1wq : List (ℤ × Form) := [(-22667293489864199985263,PureShearRowTable.r12.form),(-378387589791944675302661,PureShearRowTable.r13.form),(-139988670560222819909632,PureShearRowTable.r14.form),(mw51,PureShearRowTable.r17.form),(12656075803338317159914,PureShearRowTable.r18.form),(157487104188701008615575,PureShearRowTable.r19.form),(-34997134264155779692350,PureShearRowTable.r20.form),(mw51,PureShearRowTable.r21.form),(-34997134264155779692350,PureShearRowTable.r22.form),(mw51,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_1 : scanOk active4_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_1 : valid rows active4_1 b1w = true := (scan_valid_pairs rows active4_1 b1w b1wq b1w_scan_active4_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_1 b1w b1wq b1w_scan_active4_1).2
private def b2w : Weights := [(24,174985671320778898461750),(25,mw51),(28,372309938980380635025)]
private def b2wq : List (ℤ × Form) := [(174985671320778898461750,PureShearRowTable.r24.form),(mw51,PureShearRowTable.r25.form),(372309938980380635025,PureShearRowTable.r28.form)]
private theorem b2w_scan_active4_1 : scanOk active4_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_1 : valid rows active4_1 b2w = true := (scan_valid_pairs rows active4_1 b2w b2wq b2w_scan_active4_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_1 b2w b2wq b2w_scan_active4_1).2
private def b3w : Weights := [(38,395313151)]
private def b3wq : List (ℤ × Form) := [(395313151,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_1 : scanOk active4_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_1 : valid rows active4_1 b3w = true := (scan_valid_pairs rows active4_1 b3w b3wq b3w_scan_active4_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_1 b3w b3wq b3w_scan_active4_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1939075470009255613486413946 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_1, b1w_valid_active4_1, b2w_valid_active4_1, b3w_valid_active4_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_1
namespace case4_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_2 i = true → Holds x i
private def b0w : Weights := [(2,1784247266926564868852814795055200),(6,9618782073740350438226583548567241097216),(8,35799947461335662459477077376494683029504),(10,292673239818053171343292656792937431040),(11,-4586592709417510241616527342113133)]
private def b0wq : List (ℤ × Form) := [(1784247266926564868852814795055200,PureShearRowTable.r2.form),(9618782073740350438226583548567241097216,PureShearRowTable.r6.form),(35799947461335662459477077376494683029504,PureShearRowTable.r8.form),(292673239818053171343292656792937431040,PureShearRowTable.r10.form),(-4586592709417510241616527342113133,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_2 : scanOk active4_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_2 : valid rows active4_2 b0w = true := (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan_active4_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_2 b0w b0wq b0w_scan_active4_2).2
private def b1w : Weights := [(13,-17070745211284476499308146179435102),(14,-7136995874075920878991809366196224),(17,752566157506340271272142634271080),(18,1257749604905052925249017386604),(19,8029112701169541909837666577748400),(20,mw52),(21,mw53),(22,mw52),(23,mw53)]
private def b1wq : List (ℤ × Form) := [(-17070745211284476499308146179435102,PureShearRowTable.r13.form),(-7136995874075920878991809366196224,PureShearRowTable.r14.form),(752566157506340271272142634271080,PureShearRowTable.r17.form),(1257749604905052925249017386604,PureShearRowTable.r18.form),(8029112701169541909837666577748400,PureShearRowTable.r19.form),(mw52,PureShearRowTable.r20.form),(mw53,PureShearRowTable.r21.form),(mw52,PureShearRowTable.r22.form),(mw53,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_2 : scanOk active4_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_2 : valid rows active4_2 b1w = true := (scan_valid_pairs rows active4_2 b1w b1wq b1w_scan_active4_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_2 b1w b1wq b1w_scan_active4_2).2
private def b2w : Weights := [(24,8921236334632824344264073975276000),(25,mw53),(29,mw54)]
private def b2wq : List (ℤ × Form) := [(8921236334632824344264073975276000,PureShearRowTable.r24.form),(mw53,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r29.form)]
private theorem b2w_scan_active4_2 : scanOk active4_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_2 : valid rows active4_2 b2w = true := (scan_valid_pairs rows active4_2 b2w b2wq b2w_scan_active4_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_2 b2w b2wq b2w_scan_active4_2).2
private def b3w : Weights := [(38,mw36)]
private def b3wq : List (ℤ × Form) := [(mw36,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_2 : scanOk active4_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_2 : valid rows active4_2 b3w = true := (scan_valid_pairs rows active4_2 b3w b3wq b3w_scan_active4_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_2 b3w b3wq b3w_scan_active4_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    636496792710810224617680113024574005 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_2, b1w_valid_active4_2, b2w_valid_active4_2, b3w_valid_active4_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_2
namespace case4_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_3 i = true → Holds x i
private def b0w : Weights := [(2,1784245640771781229275572582763300),(6,9618770344952978256262591205311657279488),(8,35799915340294152372209668167983784001536),(10,292670132647339799448332566651367063552),(11,-4586587116695870521670623400359944)]
private def b0wq : List (ℤ × Form) := [(1784245640771781229275572582763300,PureShearRowTable.r2.form),(9618770344952978256262591205311657279488,PureShearRowTable.r6.form),(35799915340294152372209668167983784001536,PureShearRowTable.r8.form),(292670132647339799448332566651367063552,PureShearRowTable.r10.form),(-4586587116695870521670623400359944,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_3 : scanOk active4_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_3 : valid rows active4_3 b0w = true := (scan_valid_pairs rows active4_3 b0w b0wq b0w_scan_active4_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_3 b0w b0wq b0w_scan_active4_3).2
private def b1w : Weights := [(13,-17070729894778324304680666049949543),(14,-7136989369450583026560285326442496),(17,752566826043401467714562525697824),(18,1256233610811290993518865102505),(19,8029105383473015531740076622434850),(20,mw55),(21,mw56),(22,mw55),(23,mw56)]
private def b1wq : List (ℤ × Form) := [(-17070729894778324304680666049949543,PureShearRowTable.r13.form),(-7136989369450583026560285326442496,PureShearRowTable.r14.form),(752566826043401467714562525697824,PureShearRowTable.r17.form),(1256233610811290993518865102505,PureShearRowTable.r18.form),(8029105383473015531740076622434850,PureShearRowTable.r19.form),(mw55,PureShearRowTable.r20.form),(mw56,PureShearRowTable.r21.form),(mw55,PureShearRowTable.r22.form),(mw56,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_3 : scanOk active4_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_3 : valid rows active4_3 b1w = true := (scan_valid_pairs rows active4_3 b1w b1wq b1w_scan_active4_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_3 b1w b1wq b1w_scan_active4_3).2
private def b2w : Weights := [(24,8921228203858906146377862913816500),(25,mw56),(30,mw54)]
private def b2wq : List (ℤ × Form) := [(8921228203858906146377862913816500,PureShearRowTable.r24.form),(mw56,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r30.form)]
private theorem b2w_scan_active4_3 : scanOk active4_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_3 : valid rows active4_3 b2w = true := (scan_valid_pairs rows active4_3 b2w b2wq b2w_scan_active4_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_3 b2w b2wq b2w_scan_active4_3).2
private def b3w : Weights := [(38,mw40)]
private def b3wq : List (ℤ × Form) := [(mw40,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_3 : scanOk active4_3 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_3 : valid rows active4_3 b3w = true := (scan_valid_pairs rows active4_3 b3w b3wq b3w_scan_active4_3).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_3 b3w b3wq b3w_scan_active4_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_3 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    632266178987151945807448938377618737 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_3, b1w_valid_active4_3, b2w_valid_active4_3, b3w_valid_active4_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_3
namespace case4_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_4 i = true → Holds x i
private def b0w : Weights := [(2,1784243244740164713789883320852900),(6,9618754697641302068023253577524192477184),(8,35799855877137292565445473352865321844736),(10,292670514645933398574773337724903489536),(11,-4586579655476237329494120396387192)]
private def b0wq : List (ℤ × Form) := [(1784243244740164713789883320852900,PureShearRowTable.r2.form),(9618754697641302068023253577524192477184,PureShearRowTable.r6.form),(35799855877137292565445473352865321844736,PureShearRowTable.r8.form),(292670514645933398574773337724903489536,PureShearRowTable.r10.form),(-4586579655476237329494120396387192,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_4 : scanOk active4_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_4 : valid rows active4_4 b0w = true := (scan_valid_pairs rows active4_4 b0w b0wq b0w_scan_active4_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_4 b0w b0wq b0w_scan_active4_4).2
private def b1w : Weights := [(13,-17070701540535589487765061069901143),(14,-7136979785314976820644935052034048),(17,752565445876469400573810269986032),(18,1254768611674058590725852214761),(19,8029094601330741212054474943838050),(20,mw57),(21,mw58),(22,mw57),(23,mw58)]
private def b1wq : List (ℤ × Form) := [(-17070701540535589487765061069901143,PureShearRowTable.r13.form),(-7136979785314976820644935052034048,PureShearRowTable.r14.form),(752565445876469400573810269986032,PureShearRowTable.r17.form),(1254768611674058590725852214761,PureShearRowTable.r18.form),(8029094601330741212054474943838050,PureShearRowTable.r19.form),(mw57,PureShearRowTable.r20.form),(mw58,PureShearRowTable.r21.form),(mw57,PureShearRowTable.r22.form),(mw58,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_4 : scanOk active4_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_4 : valid rows active4_4 b1w = true := (scan_valid_pairs rows active4_4 b1w b1wq b1w_scan_active4_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_4 b1w b1wq b1w_scan_active4_4).2
private def b2w : Weights := [(24,8921216223700823568949416604264500),(25,mw58),(31,mw54)]
private def b2wq : List (ℤ × Form) := [(8921216223700823568949416604264500,PureShearRowTable.r24.form),(mw58,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r31.form)]
private theorem b2w_scan_active4_4 : scanOk active4_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_4 : valid rows active4_4 b2w = true := (scan_valid_pairs rows active4_4 b2w b2wq b2w_scan_active4_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_4 b2w b2wq b2w_scan_active4_4).2
private def b3w : Weights := [(38,mw43)]
private def b3wq : List (ℤ × Form) := [(mw43,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_4 : scanOk active4_4 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_4 : valid rows active4_4 b3w = true := (scan_valid_pairs rows active4_4 b3w b3wq b3w_scan_active4_4).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_4 b3w b3wq b3w_scan_active4_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_4 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    630377488019215959587094347971210949 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_4, b1w_valid_active4_4, b2w_valid_active4_4, b3w_valid_active4_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_4
namespace case4_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_5 i = true → Holds x i
private def b0w : Weights := [(2,3568494532841564532429453964301700),(6,19237564142027406299956270738690107506688),(8,71599894902374820248947974199168473235456),(10,585346479470177326137380867253928460288),(11,-9173185416234686994531760567994169)]
private def b0wq : List (ℤ × Form) := [(3568494532841564532429453964301700,PureShearRowTable.r2.form),(19237564142027406299956270738690107506688,PureShearRowTable.r6.form),(71599894902374820248947974199168473235456,PureShearRowTable.r8.form),(585346479470177326137380867253928460288,PureShearRowTable.r10.form),(-9173185416234686994531760567994169,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_5 : scanOk active4_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_5 : valid rows active4_5 b0w = true := (scan_valid_pairs rows active4_5 b0w b0wq b0w_scan_active4_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_5 b0w b0wq b0w_scan_active4_5).2
private def b1w : Weights := [(13,-34141490412890825390314089870056378),(14,-14273991744105577078060213604450304),(17,1505132314586019060620959402474256),(18,2515499209096836053330663373033),(19,16058225397787040395932542839357650),(20,mw59),(21,mw60),(22,mw59),(23,mw60)]
private def b1wq : List (ℤ × Form) := [(-34141490412890825390314089870056378,PureShearRowTable.r13.form),(-14273991744105577078060213604450304,PureShearRowTable.r14.form),(1505132314586019060620959402474256,PureShearRowTable.r17.form),(2515499209096836053330663373033,PureShearRowTable.r18.form),(16058225397787040395932542839357650,PureShearRowTable.r19.form),(mw59,PureShearRowTable.r20.form),(mw60,PureShearRowTable.r21.form),(mw59,PureShearRowTable.r22.form),(mw60,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_5 : scanOk active4_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_5 : valid rows active4_5 b1w = true := (scan_valid_pairs rows active4_5 b1w b1wq b1w_scan_active4_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_5 b1w b1wq b1w_scan_active4_5).2
private def b2w : Weights := [(24,17842472664207822662147269821508500),(25,mw60),(32,mw54)]
private def b2wq : List (ℤ × Form) := [(17842472664207822662147269821508500,PureShearRowTable.r24.form),(mw60,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r32.form)]
private theorem b2w_scan_active4_5 : scanOk active4_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_5 : valid rows active4_5 b2w = true := (scan_valid_pairs rows active4_5 b2w b2wq b2w_scan_active4_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_5 b2w b2wq b2w_scan_active4_5).2
private def b3w : Weights := [(38,mw24)]
private def b3wq : List (ℤ × Form) := [(mw24,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_5 : scanOk active4_5 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_5 : valid rows active4_5 b3w = true := (scan_valid_pairs rows active4_5 b3w b3wq b3w_scan_active4_5).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_5 b3w b3wq b3w_scan_active4_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_5 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1272993585060281944197968327311502157 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_5, b1w_valid_active4_5, b2w_valid_active4_5, b3w_valid_active4_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_5
namespace case4_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_6 i = true → Holds x i
private def b0w : Weights := [(2,3568491280531997253274969539717900),(6,19237540684452661936028286052178939871232),(8,71599830660291800074413155782146675179520),(10,585340265128750582347460686970787725312),(11,-9173174230791407554639952684487791)]
private def b0wq : List (ℤ × Form) := [(3568491280531997253274969539717900,PureShearRowTable.r2.form),(19237540684452661936028286052178939871232,PureShearRowTable.r6.form),(71599830660291800074413155782146675179520,PureShearRowTable.r8.form),(585340265128750582347460686970787725312,PureShearRowTable.r10.form),(-9173174230791407554639952684487791,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_6 : scanOk active4_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_6 : valid rows active4_6 b0w = true := (scan_valid_pairs rows active4_6 b0w b0wq b0w_scan_active4_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_6 b0w b0wq b0w_scan_active4_6).2
private def b1w : Weights := [(13,-34141459779878521001059129611085260),(14,-14273978734854901373197165524942848),(17,1505133651660141453505799185327744),(18,2512467220909312189870358804835),(19,16058210762393987639737362928730550),(20,mw61),(21,mw62),(22,mw61),(23,mw62)]
private def b1wq : List (ℤ × Form) := [(-34141459779878521001059129611085260,PureShearRowTable.r13.form),(-14273978734854901373197165524942848,PureShearRowTable.r14.form),(1505133651660141453505799185327744,PureShearRowTable.r17.form),(2512467220909312189870358804835,PureShearRowTable.r18.form),(16058210762393987639737362928730550,PureShearRowTable.r19.form),(mw61,PureShearRowTable.r20.form),(mw62,PureShearRowTable.r21.form),(mw61,PureShearRowTable.r22.form),(mw62,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_6 : scanOk active4_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_6 : valid rows active4_6 b1w = true := (scan_valid_pairs rows active4_6 b1w b1wq b1w_scan_active4_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_6 b1w b1wq b1w_scan_active4_6).2
private def b2w : Weights := [(24,17842456402659986266374847698589500),(25,mw62),(33,mw54)]
private def b2wq : List (ℤ × Form) := [(17842456402659986266374847698589500,PureShearRowTable.r24.form),(mw62,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r33.form)]
private theorem b2w_scan_active4_6 : scanOk active4_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_6 : valid rows active4_6 b2w = true := (scan_valid_pairs rows active4_6 b2w b2wq b2w_scan_active4_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_6 b2w b2wq b2w_scan_active4_6).2
private def b3w : Weights := [(38,mw28)]
private def b3wq : List (ℤ × Form) := [(mw28,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_6 : scanOk active4_6 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_6 : valid rows active4_6 b3w = true := (scan_valid_pairs rows active4_6 b3w b3wq b3w_scan_active4_6).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_6 b3w b3wq b3w_scan_active4_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_6 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1264532357612965386577505978017591621 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_6, b1w_valid_active4_6, b2w_valid_active4_6, b3w_valid_active4_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_6
namespace case4_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_7 i = true → Holds x i
private def b0w : Weights := [(2,3568486488468764222303591015897100),(6,19237509389829309559549610796604010266624),(8,71599711733978080460884766151909750865920),(10,585341029125937780600342229117860577280),(11,-9173159308352141170286946676542287)]
private def b0wq : List (ℤ × Form) := [(3568486488468764222303591015897100,PureShearRowTable.r2.form),(19237509389829309559549610796604010266624,PureShearRowTable.r6.form),(71599711733978080460884766151909750865920,PureShearRowTable.r8.form),(585341029125937780600342229117860577280,PureShearRowTable.r10.form),(-9173159308352141170286946676542287,PureShearRowTable.r11.form)]
private theorem b0w_scan_active4_7 : scanOk active4_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_7 : valid rows active4_7 b0w = true := (scan_valid_pairs rows active4_7 b0w b0wq b0w_scan_active4_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_7 b0w b0wq b0w_scan_active4_7).2
private def b1w : Weights := [(13,-34141403071393051367227919650988460),(14,-14273959566583688961366464976125952),(17,1505130891326277319224294673904160),(18,2509537222634847384284333029347),(19,16058189198109439000366159571536950),(20,mw63),(21,mw64),(22,mw63),(23,mw64)]
private def b1wq : List (ℤ × Form) := [(-34141403071393051367227919650988460,PureShearRowTable.r13.form),(-14273959566583688961366464976125952,PureShearRowTable.r14.form),(1505130891326277319224294673904160,PureShearRowTable.r17.form),(2509537222634847384284333029347,PureShearRowTable.r18.form),(16058189198109439000366159571536950,PureShearRowTable.r19.form),(mw63,PureShearRowTable.r20.form),(mw64,PureShearRowTable.r21.form),(mw63,PureShearRowTable.r22.form),(mw64,PureShearRowTable.r23.form)]
private theorem b1w_scan_active4_7 : scanOk active4_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4_7 : valid rows active4_7 b1w = true := (scan_valid_pairs rows active4_7 b1w b1wq b1w_scan_active4_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4_7 b1w b1wq b1w_scan_active4_7).2
private def b2w : Weights := [(24,17842432442343821111517955079485500),(25,mw64),(34,mw54)]
private def b2wq : List (ℤ × Form) := [(17842432442343821111517955079485500,PureShearRowTable.r24.form),(mw64,PureShearRowTable.r25.form),(mw54,PureShearRowTable.r34.form)]
private theorem b2w_scan_active4_7 : scanOk active4_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4_7 : valid rows active4_7 b2w = true := (scan_valid_pairs rows active4_7 b2w b2wq b2w_scan_active4_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4_7 b2w b2wq b2w_scan_active4_7).2
private def b3w : Weights := [(38,mw31)]
private def b3wq : List (ℤ × Form) := [(mw31,PureShearRowTable.r38.form)]
private theorem b3w_scan_active4_7 : scanOk active4_7 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active4_7 : valid rows active4_7 b3w = true := (scan_valid_pairs rows active4_7 b3w b3wq b3w_scan_active4_7).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active4_7 b3w b3wq b3w_scan_active4_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_7 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1260754975677093414136796797204776045 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_7, b1w_valid_active4_7, b2w_valid_active4_7, b3w_valid_active4_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case4_7
namespace case5_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_0 i = true → Holds x i
private def b0w : Weights := [(2,11913902638678787762400),(6,103392788475868871421193093120),(7,16007735231698419969651900416),(8,269853128669362268694927900672),(11,-49301523435530124388310)]
private def b0wq : List (ℤ × Form) := [(11913902638678787762400,PureShearRowTable.r2.form),(103392788475868871421193093120,PureShearRowTable.r6.form),(16007735231698419969651900416,PureShearRowTable.r7.form),(269853128669362268694927900672,PureShearRowTable.r8.form),(-49301523435530124388310,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_0 : scanOk active5_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_0 : valid rows active5_0 b0w = true := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).2
private def b1w : Weights := [(12,-7633082977151117310358),(13,-128675999006920942637886),(14,-47655656002690312306688),(17,mw65),(18,4217773581946879807098),(19,53612561874054544930800),(20,-11913902638678787762400),(21,mw65),(22,-11913902638678787762400),(23,mw65)]
private def b1wq : List (ℤ × Form) := [(-7633082977151117310358,PureShearRowTable.r12.form),(-128675999006920942637886,PureShearRowTable.r13.form),(-47655656002690312306688,PureShearRowTable.r14.form),(mw65,PureShearRowTable.r17.form),(4217773581946879807098,PureShearRowTable.r18.form),(53612561874054544930800,PureShearRowTable.r19.form),(-11913902638678787762400,PureShearRowTable.r20.form),(mw65,PureShearRowTable.r21.form),(-11913902638678787762400,PureShearRowTable.r22.form),(mw65,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_0 : scanOk active5_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_0 : valid rows active5_0 b1w = true := (scan_valid_pairs rows active5_0 b1w b1wq b1w_scan_active5_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_0 b1w b1wq b1w_scan_active5_0).2
private def b2w : Weights := [(24,59569513193393938812000),(25,mw65),(27,124103152486237372525)]
private def b2wq : List (ℤ × Form) := [(59569513193393938812000,PureShearRowTable.r24.form),(mw65,PureShearRowTable.r25.form),(124103152486237372525,PureShearRowTable.r27.form)]
private theorem b2w_scan_active5_0 : scanOk active5_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_0 : valid rows active5_0 b2w = true := (scan_valid_pairs rows active5_0 b2w b2wq b2w_scan_active5_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_0 b2w b2wq b2w_scan_active5_0).2
private def b3w : Weights := [(39,134217728)]
private def b3wq : List (ℤ × Form) := [(134217728,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_0 : scanOk active5_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_0 : valid rows active5_0 b3w = true := (scan_valid_pairs rows active5_0 b3w b3wq b3w_scan_active5_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_0 b3w b3wq b3w_scan_active5_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_0 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    674817678246517393223958619 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_0, b1w_valid_active5_0, b2w_valid_active5_0, b3w_valid_active5_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_0
namespace case5_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_1 i = true → Holds x i
private def b0w : Weights := [(2,34997089001118939052050),(6,305308926396989817239466147840),(7,47542243025483647552084508672),(8,793618409613002123022774042624),(11,-145582640837187679881795)]
private def b0wq : List (ℤ × Form) := [(34997089001118939052050,PureShearRowTable.r2.form),(305308926396989817239466147840,PureShearRowTable.r6.form),(47542243025483647552084508672,PureShearRowTable.r7.form),(793618409613002123022774042624,PureShearRowTable.r8.form),(-145582640837187679881795,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_1 : scanOk active5_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_1 : valid rows active5_1 b0w = true := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).2
private def b1w : Weights := [(12,-22669908058873962188761),(13,-378426747137547551642787),(14,-139988489507902792400896),(17,mw66),(18,12653415552244933392166),(19,157486900505035225734225),(20,-34997089001118939052050),(21,mw66),(22,-34997089001118939052050),(23,mw66)]
private def b1wq : List (ℤ × Form) := [(-22669908058873962188761,PureShearRowTable.r12.form),(-378426747137547551642787,PureShearRowTable.r13.form),(-139988489507902792400896,PureShearRowTable.r14.form),(mw66,PureShearRowTable.r17.form),(12653415552244933392166,PureShearRowTable.r18.form),(157486900505035225734225,PureShearRowTable.r19.form),(-34997089001118939052050,PureShearRowTable.r20.form),(mw66,PureShearRowTable.r21.form),(-34997089001118939052050,PureShearRowTable.r22.form),(mw66,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_1 : scanOk active5_1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_1 : valid rows active5_1 b1w = true := (scan_valid_pairs rows active5_1 b1w b1wq b1w_scan_active5_1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_1 b1w b1wq b1w_scan_active5_1).2
private def b2w : Weights := [(24,174985445005594695260250),(25,mw66),(28,372309457458712117575)]
private def b2wq : List (ℤ × Form) := [(174985445005594695260250,PureShearRowTable.r24.form),(mw66,PureShearRowTable.r25.form),(372309457458712117575,PureShearRowTable.r28.form)]
private theorem b2w_scan_active5_1 : scanOk active5_1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_1 : valid rows active5_1 b2w = true := (scan_valid_pairs rows active5_1 b2w b2wq b2w_scan_active5_1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_1 b2w b2wq b2w_scan_active5_1).2
private def b3w : Weights := [(39,395313151)]
private def b3wq : List (ℤ × Form) := [(395313151,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_1 : scanOk active5_1 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_1 : valid rows active5_1 b3w = true := (scan_valid_pairs rows active5_1 b3w b3wq b3w_scan_active5_1).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_1 b3w b3wq b3w_scan_active5_1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_1 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1946266699953088224317487398 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_1, b1w_valid_active5_1, b2w_valid_active5_1, b3w_valid_active5_1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_1
namespace case5_2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_2 i = true → Holds x i
private def b0w : Weights := [(2,1784327812112049978158046305661600),(6,9619114653749943639249990608081219747840),(8,35803180744010851182942028542266696531968),(10,292640201064118742723529977993709486080),(11,-4586751295924159831643100074806795)]
private def b0wq : List (ℤ × Form) := [(1784327812112049978158046305661600,PureShearRowTable.r2.form),(9619114653749943639249990608081219747840,PureShearRowTable.r6.form),(35803180744010851182942028542266696531968,PureShearRowTable.r8.form),(292640201064118742723529977993709486080,PureShearRowTable.r10.form),(-4586751295924159831643100074806795,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_2 : scanOk active5_2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_2 : valid rows active5_2 b0w = true := (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan_active5_2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_2 b0w b0wq b0w_scan_active5_2).2
private def b1w : Weights := [(13,-17072286960606980887862219115384434),(14,-7137318055125117108063997570056192),(17,752622184204619491183052818780760),(18,1205832361796511180779702579124),(19,8029475154504224901711208375477200),(20,mw67),(21,mw68),(22,mw67),(23,mw68)]
private def b1wq : List (ℤ × Form) := [(-17072286960606980887862219115384434,PureShearRowTable.r13.form),(-7137318055125117108063997570056192,PureShearRowTable.r14.form),(752622184204619491183052818780760,PureShearRowTable.r17.form),(1205832361796511180779702579124,PureShearRowTable.r18.form),(8029475154504224901711208375477200,PureShearRowTable.r19.form),(mw67,PureShearRowTable.r20.form),(mw68,PureShearRowTable.r21.form),(mw67,PureShearRowTable.r22.form),(mw68,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_2 : scanOk active5_2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_2 : valid rows active5_2 b1w = true := (scan_valid_pairs rows active5_2 b1w b1wq b1w_scan_active5_2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_2 b1w b1wq b1w_scan_active5_2).2
private def b2w : Weights := [(24,8921639060560249890790231528308000),(25,mw68),(29,mw69)]
private def b2wq : List (ℤ × Form) := [(8921639060560249890790231528308000,PureShearRowTable.r24.form),(mw68,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r29.form)]
private theorem b2w_scan_active5_2 : scanOk active5_2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_2 : valid rows active5_2 b2w = true := (scan_valid_pairs rows active5_2 b2w b2wq b2w_scan_active5_2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_2 b2w b2wq b2w_scan_active5_2).2
private def b3w : Weights := [(39,mw36)]
private def b3wq : List (ℤ × Form) := [(mw36,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_2 : scanOk active5_2 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_2 : valid rows active5_2 b3w = true := (scan_valid_pairs rows active5_2 b3w b3wq b3w_scan_active5_2).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_2 b3w b3wq b3w_scan_active5_2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_2 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    779639003214583199183263980451913347 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_2, b1w_valid_active5_2, b2w_valid_active5_2, b3w_valid_active5_2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_2
namespace case5_3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_3 i = true → Holds x i
private def b0w : Weights := [(2,1784326185954625254309038577320700),(6,9619102924957984190245323637329242357760),(8,35803148619291443656201412836267112005632),(10,292637093786258769267355841096574828544),(11,-4586745703200332732317601984657880)]
private def b0wq : List (ℤ × Form) := [(1784326185954625254309038577320700,PureShearRowTable.r2.form),(9619102924957984190245323637329242357760,PureShearRowTable.r6.form),(35803148619291443656201412836267112005632,PureShearRowTable.r8.form),(292637093786258769267355841096574828544,PureShearRowTable.r10.form),(-4586745703200332732317601984657880,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_3 : scanOk active5_3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_3 : valid rows active5_3 b0w = true := (scan_valid_pairs rows active5_3 b0w b0wq b0w_scan_active5_3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_3 b0w b0wq b0w_scan_active5_3).2
private def b1w : Weights := [(13,-17072271642347070530033785265096241),(14,-7137311550489214908470464908099584),(17,752622852791451626489161774709728),(18,1204316372636061527170363731663),(19,8029467836795813644390673597943150),(20,mw70),(21,mw71),(22,mw70),(23,mw71)]
private def b1wq : List (ℤ × Form) := [(-17072271642347070530033785265096241,PureShearRowTable.r13.form),(-7137311550489214908470464908099584,PureShearRowTable.r14.form),(752622852791451626489161774709728,PureShearRowTable.r17.form),(1204316372636061527170363731663,PureShearRowTable.r18.form),(8029467836795813644390673597943150,PureShearRowTable.r19.form),(mw70,PureShearRowTable.r20.form),(mw71,PureShearRowTable.r21.form),(mw70,PureShearRowTable.r22.form),(mw71,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_3 : scanOk active5_3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_3 : valid rows active5_3 b1w = true := (scan_valid_pairs rows active5_3 b1w b1wq b1w_scan_active5_3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_3 b1w b1wq b1w_scan_active5_3).2
private def b2w : Weights := [(24,8921630929773126271545192886603500),(25,mw71),(30,mw69)]
private def b2wq : List (ℤ × Form) := [(8921630929773126271545192886603500,PureShearRowTable.r24.form),(mw71,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r30.form)]
private theorem b2w_scan_active5_3 : scanOk active5_3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_3 : valid rows active5_3 b2w = true := (scan_valid_pairs rows active5_3 b2w b2wq b2w_scan_active5_3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_3 b2w b2wq b2w_scan_active5_3).2
private def b3w : Weights := [(39,mw40)]
private def b3wq : List (ℤ × Form) := [(mw40,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_3 : scanOk active5_3 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_3 : valid rows active5_3 b3w = true := (scan_valid_pairs rows active5_3 b3w b3wq b3w_scan_active5_3).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_3 b3w b3wq b3w_scan_active5_3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_3 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    775407750447954730232218624293372215 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_3, b1w_valid_active5_3, b2w_valid_active5_3, b3w_valid_active5_3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_3
namespace case5_4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_4 i = true → Holds x i
private def b0w : Weights := [(2,1784323789913448728294563262936700),(6,9619087277719640046936604110666715889664),(8,35803089149873614110153578195460714135552),(10,292637475990310404542503059684266606592),(11,-4586738242015666984051038794835432)]
private def b0wq : List (ℤ × Form) := [(1784323789913448728294563262936700,PureShearRowTable.r2.form),(9619087277719640046936604110666715889664,PureShearRowTable.r6.form),(35803089149873614110153578195460714135552,PureShearRowTable.r8.form),(292637475990310404542503059684266606592,PureShearRowTable.r10.form),(-4586738242015666984051038794835432,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_4 : scanOk active5_4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_4 : valid rows active5_4 b0w = true := (scan_valid_pairs rows active5_4 b0w b0wq b0w_scan_active5_4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_4 b0w b0wq b0w_scan_active5_4).2
private def b1w : Weights := [(13,-17072243285118872695042409036379201),(14,-7137301966315368623971389621141504),(17,752621472521769527996872381359504),(18,1202851432358356284252064178319),(19,8029457054610519277325534683215150),(20,mw72),(21,mw73),(22,mw72),(23,mw73)]
private def b1wq : List (ℤ × Form) := [(-17072243285118872695042409036379201,PureShearRowTable.r13.form),(-7137301966315368623971389621141504,PureShearRowTable.r14.form),(752621472521769527996872381359504,PureShearRowTable.r17.form),(1202851432358356284252064178319,PureShearRowTable.r18.form),(8029457054610519277325534683215150,PureShearRowTable.r19.form),(mw72,PureShearRowTable.r20.form),(mw73,PureShearRowTable.r21.form),(mw72,PureShearRowTable.r22.form),(mw73,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_4 : scanOk active5_4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_4 : valid rows active5_4 b1w = true := (scan_valid_pairs rows active5_4 b1w b1wq b1w_scan_active5_4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_4 b1w b1wq b1w_scan_active5_4).2
private def b2w : Weights := [(24,8921618949567243641472816314683500),(25,mw73),(31,mw69)]
private def b2wq : List (ℤ × Form) := [(8921618949567243641472816314683500,PureShearRowTable.r24.form),(mw73,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r31.form)]
private theorem b2w_scan_active5_4 : scanOk active5_4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_4 : valid rows active5_4 b2w = true := (scan_valid_pairs rows active5_4 b2w b2wq b2w_scan_active5_4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_4 b2w b2wq b2w_scan_active5_4).2
private def b3w : Weights := [(39,mw43)]
private def b3wq : List (ℤ × Form) := [(mw43,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_4 : scanOk active5_4 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_4 : valid rows active5_4 b3w = true := (scan_valid_pairs rows active5_4 b3w b3wq b3w_scan_active5_4).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_4 b3w b3wq b3w_scan_active5_4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_4 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    773518456868019016460783303778237187 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_4, b1w_valid_active5_4, b2w_valid_active5_4, b3w_valid_active5_4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_4
namespace case5_5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_5 i = true → Holds x i
private def b0w : Weights := [(2,3568655623212489086580509909151900),(6,19238229302046404148390326623393300873216),(8,71606361467723364611043823393523978207232),(10,585280401962327199962353545579946049536),(11,-9173502589247896265216029464432383)]
private def b0wq : List (ℤ × Form) := [(3568655623212489086580509909151900,PureShearRowTable.r2.form),(19238229302046404148390326623393300873216,PureShearRowTable.r6.form),(71606361467723364611043823393523978207232,PureShearRowTable.r8.form),(585280401962327199962353545579946049536,PureShearRowTable.r10.form),(-9173502589247896265216029464432383,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_5 : scanOk active5_5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_5 : valid rows active5_5 b0w = true := (scan_valid_pairs rows active5_5 b0w b0wq b0w_scan_active5_5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_5 b0w b0wq b0w_scan_active5_5).2
private def b1w : Weights := [(13,-34144573911534960084459220597040166),(14,-14274636106203786878192765452156928),(17,1505244367982545736545510870418032),(18,2411664722909186640820186704911),(19,16058950304456200889612294591183550),(20,mw74),(21,mw75),(22,mw74),(23,mw75)]
private def b1wq : List (ℤ × Form) := [(-34144573911534960084459220597040166,PureShearRowTable.r13.form),(-14274636106203786878192765452156928,PureShearRowTable.r14.form),(1505244367982545736545510870418032,PureShearRowTable.r17.form),(2411664722909186640820186704911,PureShearRowTable.r18.form),(16058950304456200889612294591183550,PureShearRowTable.r19.form),(mw74,PureShearRowTable.r20.form),(mw75,PureShearRowTable.r21.form),(mw74,PureShearRowTable.r22.form),(mw75,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_5 : scanOk active5_5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_5 : valid rows active5_5 b1w = true := (scan_valid_pairs rows active5_5 b1w b1wq b1w_scan_active5_5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_5 b1w b1wq b1w_scan_active5_5).2
private def b2w : Weights := [(24,17843278116062445432902549545759500),(25,mw75),(32,mw69)]
private def b2wq : List (ℤ × Form) := [(17843278116062445432902549545759500,PureShearRowTable.r24.form),(mw75,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r32.form)]
private theorem b2w_scan_active5_5 : scanOk active5_5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_5 : valid rows active5_5 b2w = true := (scan_valid_pairs rows active5_5 b2w b2wq b2w_scan_active5_5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_5 b2w b2wq b2w_scan_active5_5).2
private def b3w : Weights := [(39,mw24)]
private def b3wq : List (ℤ × Form) := [(mw24,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_5 : scanOk active5_5 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_5 : valid rows active5_5 b3w = true := (scan_valid_pairs rows active5_5 b3w b3wq b3w_scan_active5_5).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_5 b3w b3wq b3w_scan_active5_5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_5 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1559278005986674455980468240394485499 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_5, b1w_valid_active5_5, b2w_valid_active5_5, b3w_valid_active5_5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_5
namespace case5_6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_6 i = true → Holds x i
private def b0w : Weights := [(2,3568652370897639638882494452470100),(6,19238205844462485250380992681889346093056),(8,71606297218284549557562591981524809154560),(10,585274187406607253050005271785676734464),(11,-9173491403800242066565033284134553)]
private def b0wq : List (ℤ × Form) := [(3568652370897639638882494452470100,PureShearRowTable.r2.form),(19238205844462485250380992681889346093056,PureShearRowTable.r6.form),(71606297218284549557562591981524809154560,PureShearRowTable.r8.form),(585274187406607253050005271785676734464,PureShearRowTable.r10.form),(-9173491403800242066565033284134553,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_6 : scanOk active5_6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_6 : valid rows active5_6 b0w = true := (scan_valid_pairs rows active5_6 b0w b0wq b0w_scan_active5_6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_6 b0w b0wq b0w_scan_active5_6).2
private def b1w : Weights := [(13,-34144543275015139368802352896463780),(14,-14274623096931982479005700128243712),(17,1505245705156210007157728782275968),(18,2408632744588287333601509009989),(19,16058935669039378374971225036115450),(20,mw76),(21,mw77),(22,mw76),(23,mw77)]
private def b1wq : List (ℤ × Form) := [(-34144543275015139368802352896463780,PureShearRowTable.r13.form),(-14274623096931982479005700128243712,PureShearRowTable.r14.form),(1505245705156210007157728782275968,PureShearRowTable.r17.form),(2408632744588287333601509009989,PureShearRowTable.r18.form),(16058935669039378374971225036115450,PureShearRowTable.r19.form),(mw76,PureShearRowTable.r20.form),(mw77,PureShearRowTable.r21.form),(mw76,PureShearRowTable.r22.form),(mw77,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_6 : scanOk active5_6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_6 : valid rows active5_6 b1w = true := (scan_valid_pairs rows active5_6 b1w b1wq b1w_scan_active5_6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_6 b1w b1wq b1w_scan_active5_6).2
private def b2w : Weights := [(24,17843261854488198194412472262350500),(25,mw77),(33,mw69)]
private def b2wq : List (ℤ × Form) := [(17843261854488198194412472262350500,PureShearRowTable.r24.form),(mw77,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r33.form)]
private theorem b2w_scan_active5_6 : scanOk active5_6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_6 : valid rows active5_6 b2w = true := (scan_valid_pairs rows active5_6 b2w b2wq b2w_scan_active5_6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_6 b2w b2wq b2w_scan_active5_6).2
private def b3w : Weights := [(39,mw28)]
private def b3wq : List (ℤ × Form) := [(mw28,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_6 : scanOk active5_6 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_6 : valid rows active5_6 b3w = true := (scan_valid_pairs rows active5_6 b3w b3wq b3w_scan_active5_6).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_6 b3w b3wq b3w_scan_active5_6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_6 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1550815500453417518078377528077403235 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_6, b1w_valid_active5_6, b2w_valid_active5_6, b3w_valid_active5_6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_6
namespace case5_7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_7 i = true → Holds x i
private def b0w : Weights := [(2,3568647578815286586853543823702100),(6,19238174549985796963763553628564293156864),(8,71606178279448890465466922699912013414400),(10,585274951814710523600299708961060290560),(11,-9173476481430910570031906904489657)]
private def b0wq : List (ℤ × Form) := [(3568647578815286586853543823702100,PureShearRowTable.r2.form),(19238174549985796963763553628564293156864,PureShearRowTable.r6.form),(71606178279448890465466922699912013414400,PureShearRowTable.r8.form),(585274951814710523600299708961060290560,PureShearRowTable.r10.form),(-9173476481430910570031906904489657,PureShearRowTable.r11.form)]
private theorem b0w_scan_active5_7 : scanOk active5_7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_7 : valid rows active5_7 b0w = true := (scan_valid_pairs rows active5_7 b0w b0wq b0w_scan_active5_7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_7 b0w b0wq b0w_scan_active5_7).2
private def b1w : Weights := [(13,-34144486560558743698819600439029700),(14,-14274603928584289910007549554327552),(17,1505242944616845810173149995575520),(18,2405702864032876847764909903301),(19,16058914104668789640840947206659450),(20,mw78),(21,mw79),(22,mw78),(23,mw79)]
private def b1wq : List (ℤ × Form) := [(-34144486560558743698819600439029700,PureShearRowTable.r13.form),(-14274603928584289910007549554327552,PureShearRowTable.r14.form),(1505242944616845810173149995575520,PureShearRowTable.r17.form),(2405702864032876847764909903301,PureShearRowTable.r18.form),(16058914104668789640840947206659450,PureShearRowTable.r19.form),(mw78,PureShearRowTable.r20.form),(mw79,PureShearRowTable.r21.form),(mw78,PureShearRowTable.r22.form),(mw79,PureShearRowTable.r23.form)]
private theorem b1w_scan_active5_7 : scanOk active5_7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5_7 : valid rows active5_7 b1w = true := (scan_valid_pairs rows active5_7 b1w b1wq b1w_scan_active5_7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5_7 b1w b1wq b1w_scan_active5_7).2
private def b2w : Weights := [(24,17843237894076432934267719118510500),(25,mw79),(34,mw69)]
private def b2wq : List (ℤ × Form) := [(17843237894076432934267719118510500,PureShearRowTable.r24.form),(mw79,PureShearRowTable.r25.form),(mw69,PureShearRowTable.r34.form)]
private theorem b2w_scan_active5_7 : scanOk active5_7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5_7 : valid rows active5_7 b2w = true := (scan_valid_pairs rows active5_7 b2w b2wq b2w_scan_active5_7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5_7 b2w b2wq b2w_scan_active5_7).2
private def b3w : Weights := [(39,mw31)]
private def b3wq : List (ℤ × Form) := [(mw31,PureShearRowTable.r39.form)]
private theorem b3w_scan_active5_7 : scanOk active5_7 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active5_7 : valid rows active5_7 b3w = true := (scan_valid_pairs rows active5_7 b3w b3wq b3w_scan_active5_7).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active5_7 b3w b3wq b3w_scan_active5_7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_7 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1547036913293546090535506887047133179 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_7, b1w_valid_active5_7, b2w_valid_active5_7, b3w_valid_active5_7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case5_7
theorem infeasible (branch : Fin 48) (x : ℕ → ℚ) (hx : x 0=1)
    (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0_0.infeasible x hx h
  · exact case0_1.infeasible x hx h
  · exact case0_2.infeasible x hx h
  · exact case0_3.infeasible x hx h
  · exact case0_4.infeasible x hx h
  · exact case0_5.infeasible x hx h
  · exact case0_6.infeasible x hx h
  · exact case0_7.infeasible x hx h
  · exact case1_0.infeasible x hx h
  · exact case1_1.infeasible x hx h
  · exact case1_2.infeasible x hx h
  · exact case1_3.infeasible x hx h
  · exact case1_4.infeasible x hx h
  · exact case1_5.infeasible x hx h
  · exact case1_6.infeasible x hx h
  · exact case1_7.infeasible x hx h
  · exact case2_0.infeasible x hx h
  · exact case2_1.infeasible x hx h
  · exact case2_2.infeasible x hx h
  · exact case2_3.infeasible x hx h
  · exact case2_4.infeasible x hx h
  · exact case2_5.infeasible x hx h
  · exact case2_6.infeasible x hx h
  · exact case2_7.infeasible x hx h
  · exact case3_0.infeasible x hx h
  · exact case3_1.infeasible x hx h
  · exact case3_2.infeasible x hx h
  · exact case3_3.infeasible x hx h
  · exact case3_4.infeasible x hx h
  · exact case3_5.infeasible x hx h
  · exact case3_6.infeasible x hx h
  · exact case3_7.infeasible x hx h
  · exact case4_0.infeasible x hx h
  · exact case4_1.infeasible x hx h
  · exact case4_2.infeasible x hx h
  · exact case4_3.infeasible x hx h
  · exact case4_4.infeasible x hx h
  · exact case4_5.infeasible x hx h
  · exact case4_6.infeasible x hx h
  · exact case4_7.infeasible x hx h
  · exact case5_0.infeasible x hx h
  · exact case5_1.infeasible x hx h
  · exact case5_2.infeasible x hx h
  · exact case5_3.infeasible x hx h
  · exact case5_4.infeasible x hx h
  · exact case5_5.infeasible x hx h
  · exact case5_6.infeasible x hx h
  · exact case5_7.infeasible x hx h
end pureShear
end ProximityPrize.SubmissionBinaryLower.BetaKernel
