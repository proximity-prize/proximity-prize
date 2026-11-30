import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaSmallPower
section Merged_BetaKernelAlphaSmallPower
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaSmallPowerRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r8 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r9 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r13 : Row := ⟨(n 1048576 (n 0 (n (-6) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-2) z z) (n (-2) z z)))), .le⟩
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 4194304 (n 0 (n (-20) (n 0 (n (-1) z z) z) (n (-4) (n (-2) z z) z)) (n 0 z (n 4 z z))) (n 0 z (n 0 (n (-4) z z) z))), .le⟩
def r16 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r17 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r18 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r22 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r23 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r24 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r25 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r26 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r27 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end AlphaSmallPowerRowTable
namespace alphaSmallPower
open AlphaSmallPowerRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 16) || [16,17,18,19].contains i
def active1 (i : ℕ) : Bool := (i < 16) || [16,17,18,20].contains i
def active2 (i : ℕ) : Bool := (i < 16) || [16,17,19,21].contains i
def active3 (i : ℕ) : Bool := (i < 16) || [16,17,20,21].contains i
def active4 (i : ℕ) : Bool := (i < 16) || [16,18,19,22].contains i
def active5 (i : ℕ) : Bool := (i < 16) || [16,18,20,22].contains i
def active6 (i : ℕ) : Bool := (i < 16) || [16,19,21,22].contains i
def active7 (i : ℕ) : Bool := (i < 16) || [16,20,21,22].contains i
def active8 (i : ℕ) : Bool := (i < 16) || [17,18,19,23].contains i
def active9 (i : ℕ) : Bool := (i < 16) || [17,18,20,23].contains i
def active10 (i : ℕ) : Bool := (i < 16) || [17,19,21,23].contains i
def active11 (i : ℕ) : Bool := (i < 16) || [17,20,21,23].contains i
def active12 (i : ℕ) : Bool := (i < 16) || [18,19,22,23].contains i
def active13 (i : ℕ) : Bool := (i < 16) || [18,20,22,23].contains i
def active14 (i : ℕ) : Bool := (i < 16) || [19,21,22,23].contains i
def active15 (i : ℕ) : Bool := (i < 16) || [20,21,22,23].contains i
def active16 (i : ℕ) : Bool := (i < 16) || [17,18,19,24].contains i
def active17 (i : ℕ) : Bool := (i < 16) || [17,18,20,24].contains i
def active18 (i : ℕ) : Bool := (i < 16) || [17,19,21,24].contains i
def active19 (i : ℕ) : Bool := (i < 16) || [17,20,21,24].contains i
def active20 (i : ℕ) : Bool := (i < 16) || [18,19,22,24].contains i
def active21 (i : ℕ) : Bool := (i < 16) || [18,20,22,24].contains i
def active22 (i : ℕ) : Bool := (i < 16) || [19,21,22,24].contains i
def active23 (i : ℕ) : Bool := (i < 16) || [20,21,22,24].contains i
def active24 (i : ℕ) : Bool := (i < 16) || [17,18,19,25].contains i
def active25 (i : ℕ) : Bool := (i < 16) || [17,18,20,25].contains i
def active26 (i : ℕ) : Bool := (i < 16) || [17,19,21,25].contains i
def active27 (i : ℕ) : Bool := (i < 16) || [17,20,21,25].contains i
def active28 (i : ℕ) : Bool := (i < 16) || [18,19,22,25].contains i
def active29 (i : ℕ) : Bool := (i < 16) || [18,20,22,25].contains i
def active30 (i : ℕ) : Bool := (i < 16) || [19,21,22,25].contains i
def active31 (i : ℕ) : Bool := (i < 16) || [20,21,22,25].contains i
def active32 (i : ℕ) : Bool := (i < 16) || [17,18,19,26].contains i
def active33 (i : ℕ) : Bool := (i < 16) || [17,18,20,26].contains i
def active34 (i : ℕ) : Bool := (i < 16) || [17,19,21,26].contains i
def active35 (i : ℕ) : Bool := (i < 16) || [17,20,21,26].contains i
def active36 (i : ℕ) : Bool := (i < 16) || [18,19,22,26].contains i
def active37 (i : ℕ) : Bool := (i < 16) || [18,20,22,26].contains i
def active38 (i : ℕ) : Bool := (i < 16) || [19,21,22,26].contains i
def active39 (i : ℕ) : Bool := (i < 16) || [20,21,22,26].contains i
def active40 (i : ℕ) : Bool := (i < 16) || [17,18,19,27].contains i
def active41 (i : ℕ) : Bool := (i < 16) || [17,18,20,27].contains i
def active42 (i : ℕ) : Bool := (i < 16) || [17,19,21,27].contains i
def active43 (i : ℕ) : Bool := (i < 16) || [17,20,21,27].contains i
def active44 (i : ℕ) : Bool := (i < 16) || [18,19,22,27].contains i
def active45 (i : ℕ) : Bool := (i < 16) || [18,20,22,27].contains i
def active46 (i : ℕ) : Bool := (i < 16) || [19,21,22,27].contains i
def active47 (i : ℕ) : Bool := (i < 16) || [20,21,22,27].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 16
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 2927914151377992
def mw1 : ℤ := 668074598892184
def mw2 : ℤ := 668037229196968
def mw3 : ℤ := -2130376604615700
def mw4 : ℤ := 2926484024383728
def mw5 : ℤ := 204594468867726
def mw6 : ℤ := 166783648105959
def mw7 : ℤ := 667134592423836
def mw8 : ℤ := 500350944317877
def mw9 : ℤ := 1000701888635754
def mw10 : ℤ := 1463955182323200
def mw11 : ℤ := 333936575471416
def mw12 : ℤ := 333897826434064
def mw13 : ℤ := -1065186924661992
def mw14 : ℤ := 1463260183964808
def mw15 : ℤ := 102261989716566
def mw16 : ℤ := 83389208169897
def mw17 : ℤ := 333556832679588
def mw18 : ℤ := 500335249019382
def mw19 : ℤ := 5855828265263592
def mw20 : ℤ := 1336149189230056
def mw21 : ℤ := 1336074449839624
def mw22 : ℤ := -4260753181951284
def mw23 : ℤ := 5852968011293856
def mw24 : ℤ := 409188935113962
def mw25 : ℤ := 333567294076089
def mw26 : ℤ := 1334269176304356
def mw27 : ℤ := 1000701882228267
def mw28 : ℤ := 2001403764456534
def mw29 : ℤ := 1951940230600136
def mw30 : ℤ := 445248764443784
def mw31 : ℤ := 445197099060648
def mw32 : ℤ := -1420249223789284
def mw33 : ℤ := 1951013566128544
def mw34 : ℤ := 136349318748258
def mw35 : ℤ := 111185610181253
def mw36 : ℤ := 444742440725012
def mw37 : ℤ := 667113661087518
def wb0 : Weights := [(1,18960),(3,2568),(5,-2568),(6,4066),(7,214),(9,1391),(10,1284),(11,107)]
def wb0q : List (ℤ × Form) := [(18960,AlphaSmallPowerRowTable.r1.form),(2568,AlphaSmallPowerRowTable.r3.form),(-2568,AlphaSmallPowerRowTable.r5.form),(4066,AlphaSmallPowerRowTable.r6.form),(214,AlphaSmallPowerRowTable.r7.form),(1391,AlphaSmallPowerRowTable.r9.form),(1284,AlphaSmallPowerRowTable.r10.form),(107,AlphaSmallPowerRowTable.r11.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(12,-214),(13,214),(15,214),(16,12),(17,856),(19,214)]
def wb1q : List (ℤ × Form) := [(-214,AlphaSmallPowerRowTable.r12.form),(214,AlphaSmallPowerRowTable.r13.form),(214,AlphaSmallPowerRowTable.r15.form),(12,AlphaSmallPowerRowTable.r16.form),(856,AlphaSmallPowerRowTable.r17.form),(214,AlphaSmallPowerRowTable.r19.form)]
theorem wb1_scan_active0 : scanOk active0 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0 : valid rows active0 wb1 = true := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).2
theorem wb1_scan_active2 : scanOk active2 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active2 : valid rows active2 wb1 = true := (scan_valid_pairs rows active2 wb1 wb1q wb1_scan_active2).1
def wb2 : Weights := [(1,18960),(3,2568),(5,-2568),(6,4066),(7,214),(8,214),(9,1391),(10,1284)]
def wb2q : List (ℤ × Form) := [(18960,AlphaSmallPowerRowTable.r1.form),(2568,AlphaSmallPowerRowTable.r3.form),(-2568,AlphaSmallPowerRowTable.r5.form),(4066,AlphaSmallPowerRowTable.r6.form),(214,AlphaSmallPowerRowTable.r7.form),(214,AlphaSmallPowerRowTable.r8.form),(1391,AlphaSmallPowerRowTable.r9.form),(1284,AlphaSmallPowerRowTable.r10.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(12,-214),(13,214),(15,214),(16,12),(17,856),(20,107)]
def wb3q : List (ℤ × Form) := [(-214,AlphaSmallPowerRowTable.r12.form),(214,AlphaSmallPowerRowTable.r13.form),(214,AlphaSmallPowerRowTable.r15.form),(12,AlphaSmallPowerRowTable.r16.form),(856,AlphaSmallPowerRowTable.r17.form),(107,AlphaSmallPowerRowTable.r20.form)]
theorem wb3_scan_active1 : scanOk active1 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active1 : valid rows active1 wb3 = true := (scan_valid_pairs rows active1 wb3 wb3q wb3_scan_active1).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active1 wb3 wb3q wb3_scan_active1).2
theorem wb3_scan_active3 : scanOk active3 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active3 : valid rows active3 wb3 = true := (scan_valid_pairs rows active3 wb3 wb3q wb3_scan_active3).1
def wb4 : Weights := [(1,18960),(3,2568),(5,-2568),(6,4066),(7,214),(9,107),(10,1284),(11,535)]
def wb4q : List (ℤ × Form) := [(18960,AlphaSmallPowerRowTable.r1.form),(2568,AlphaSmallPowerRowTable.r3.form),(-2568,AlphaSmallPowerRowTable.r5.form),(4066,AlphaSmallPowerRowTable.r6.form),(214,AlphaSmallPowerRowTable.r7.form),(107,AlphaSmallPowerRowTable.r9.form),(1284,AlphaSmallPowerRowTable.r10.form),(535,AlphaSmallPowerRowTable.r11.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(12,-214),(13,214),(15,214),(16,12),(19,214),(22,856)]
def wb5q : List (ℤ × Form) := [(-214,AlphaSmallPowerRowTable.r12.form),(214,AlphaSmallPowerRowTable.r13.form),(214,AlphaSmallPowerRowTable.r15.form),(12,AlphaSmallPowerRowTable.r16.form),(214,AlphaSmallPowerRowTable.r19.form),(856,AlphaSmallPowerRowTable.r22.form)]
theorem wb5_scan_active4 : scanOk active4 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active4 : valid rows active4 wb5 = true := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).2
theorem wb5_scan_active6 : scanOk active6 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active6 : valid rows active6 wb5 = true := (scan_valid_pairs rows active6 wb5 wb5q wb5_scan_active6).1
def wb6 : Weights := [(1,18960),(3,2568),(5,-2568),(6,4066),(7,214),(8,214),(9,107),(10,1284),(11,428)]
def wb6q : List (ℤ × Form) := [(18960,AlphaSmallPowerRowTable.r1.form),(2568,AlphaSmallPowerRowTable.r3.form),(-2568,AlphaSmallPowerRowTable.r5.form),(4066,AlphaSmallPowerRowTable.r6.form),(214,AlphaSmallPowerRowTable.r7.form),(214,AlphaSmallPowerRowTable.r8.form),(107,AlphaSmallPowerRowTable.r9.form),(1284,AlphaSmallPowerRowTable.r10.form),(428,AlphaSmallPowerRowTable.r11.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(12,-214),(13,214),(15,214),(16,12),(20,107),(22,856)]
def wb7q : List (ℤ × Form) := [(-214,AlphaSmallPowerRowTable.r12.form),(214,AlphaSmallPowerRowTable.r13.form),(214,AlphaSmallPowerRowTable.r15.form),(12,AlphaSmallPowerRowTable.r16.form),(107,AlphaSmallPowerRowTable.r20.form),(856,AlphaSmallPowerRowTable.r22.form)]
theorem wb7_scan_active5 : scanOk active5 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active5 : valid rows active5 wb7 = true := (scan_valid_pairs rows active5 wb7 wb7q wb7_scan_active5).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows active5 wb7 wb7q wb7_scan_active5).2
theorem wb7_scan_active7 : scanOk active7 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active7 : valid rows active7 wb7 = true := (scan_valid_pairs rows active7 wb7 wb7q wb7_scan_active7).1
def wb8 : Weights := [(1,9480),(3,1284),(4,6),(5,-1284),(6,2020),(7,106),(9,689),(10,636),(11,53)]
def wb8q : List (ℤ × Form) := [(9480,AlphaSmallPowerRowTable.r1.form),(1284,AlphaSmallPowerRowTable.r3.form),(6,AlphaSmallPowerRowTable.r4.form),(-1284,AlphaSmallPowerRowTable.r5.form),(2020,AlphaSmallPowerRowTable.r6.form),(106,AlphaSmallPowerRowTable.r7.form),(689,AlphaSmallPowerRowTable.r9.form),(636,AlphaSmallPowerRowTable.r10.form),(53,AlphaSmallPowerRowTable.r11.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(12,-106),(13,106),(15,106),(17,424),(19,106),(23,6)]
def wb9q : List (ℤ × Form) := [(-106,AlphaSmallPowerRowTable.r12.form),(106,AlphaSmallPowerRowTable.r13.form),(106,AlphaSmallPowerRowTable.r15.form),(424,AlphaSmallPowerRowTable.r17.form),(106,AlphaSmallPowerRowTable.r19.form),(6,AlphaSmallPowerRowTable.r23.form)]
theorem wb9_scan_active10 : scanOk active10 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active10 : valid rows active10 wb9 = true := (scan_valid_pairs rows active10 wb9 wb9q wb9_scan_active10).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows active10 wb9 wb9q wb9_scan_active10).2
theorem wb9_scan_active8 : scanOk active8 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active8 : valid rows active8 wb9 = true := (scan_valid_pairs rows active8 wb9 wb9q wb9_scan_active8).1
def wb10 : Weights := [(1,9480),(3,1284),(4,6),(5,-1284),(6,2020),(7,106),(8,106),(9,689),(10,636)]
def wb10q : List (ℤ × Form) := [(9480,AlphaSmallPowerRowTable.r1.form),(1284,AlphaSmallPowerRowTable.r3.form),(6,AlphaSmallPowerRowTable.r4.form),(-1284,AlphaSmallPowerRowTable.r5.form),(2020,AlphaSmallPowerRowTable.r6.form),(106,AlphaSmallPowerRowTable.r7.form),(106,AlphaSmallPowerRowTable.r8.form),(689,AlphaSmallPowerRowTable.r9.form),(636,AlphaSmallPowerRowTable.r10.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(12,-106),(13,106),(15,106),(17,424),(20,53),(23,6)]
def wb11q : List (ℤ × Form) := [(-106,AlphaSmallPowerRowTable.r12.form),(106,AlphaSmallPowerRowTable.r13.form),(106,AlphaSmallPowerRowTable.r15.form),(424,AlphaSmallPowerRowTable.r17.form),(53,AlphaSmallPowerRowTable.r20.form),(6,AlphaSmallPowerRowTable.r23.form)]
theorem wb11_scan_active11 : scanOk active11 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active11 : valid rows active11 wb11 = true := (scan_valid_pairs rows active11 wb11 wb11q wb11_scan_active11).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows active11 wb11 wb11q wb11_scan_active11).2
theorem wb11_scan_active9 : scanOk active9 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active9 : valid rows active9 wb11 = true := (scan_valid_pairs rows active9 wb11 wb11q wb11_scan_active9).1
def wb12 : Weights := [(1,9480),(3,1284),(4,6),(5,-1284),(6,2020),(7,106),(9,53),(10,636),(11,265)]
def wb12q : List (ℤ × Form) := [(9480,AlphaSmallPowerRowTable.r1.form),(1284,AlphaSmallPowerRowTable.r3.form),(6,AlphaSmallPowerRowTable.r4.form),(-1284,AlphaSmallPowerRowTable.r5.form),(2020,AlphaSmallPowerRowTable.r6.form),(106,AlphaSmallPowerRowTable.r7.form),(53,AlphaSmallPowerRowTable.r9.form),(636,AlphaSmallPowerRowTable.r10.form),(265,AlphaSmallPowerRowTable.r11.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(12,-106),(13,106),(15,106),(19,106),(22,424),(23,6)]
def wb13q : List (ℤ × Form) := [(-106,AlphaSmallPowerRowTable.r12.form),(106,AlphaSmallPowerRowTable.r13.form),(106,AlphaSmallPowerRowTable.r15.form),(106,AlphaSmallPowerRowTable.r19.form),(424,AlphaSmallPowerRowTable.r22.form),(6,AlphaSmallPowerRowTable.r23.form)]
theorem wb13_scan_active12 : scanOk active12 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active12 : valid rows active12 wb13 = true := (scan_valid_pairs rows active12 wb13 wb13q wb13_scan_active12).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows active12 wb13 wb13q wb13_scan_active12).2
theorem wb13_scan_active14 : scanOk active14 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active14 : valid rows active14 wb13 = true := (scan_valid_pairs rows active14 wb13 wb13q wb13_scan_active14).1
def wb14 : Weights := [(1,9480),(3,1284),(4,6),(5,-1284),(6,2020),(7,106),(8,106),(9,53),(10,636),(11,212)]
def wb14q : List (ℤ × Form) := [(9480,AlphaSmallPowerRowTable.r1.form),(1284,AlphaSmallPowerRowTable.r3.form),(6,AlphaSmallPowerRowTable.r4.form),(-1284,AlphaSmallPowerRowTable.r5.form),(2020,AlphaSmallPowerRowTable.r6.form),(106,AlphaSmallPowerRowTable.r7.form),(106,AlphaSmallPowerRowTable.r8.form),(53,AlphaSmallPowerRowTable.r9.form),(636,AlphaSmallPowerRowTable.r10.form),(212,AlphaSmallPowerRowTable.r11.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(12,-106),(13,106),(15,106),(20,53),(22,424),(23,6)]
def wb15q : List (ℤ × Form) := [(-106,AlphaSmallPowerRowTable.r12.form),(106,AlphaSmallPowerRowTable.r13.form),(106,AlphaSmallPowerRowTable.r15.form),(53,AlphaSmallPowerRowTable.r20.form),(424,AlphaSmallPowerRowTable.r22.form),(6,AlphaSmallPowerRowTable.r23.form)]
theorem wb15_scan_active13 : scanOk active13 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active13 : valid rows active13 wb15 = true := (scan_valid_pairs rows active13 wb15 wb15q wb15_scan_active13).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows active13 wb15 wb15q wb15_scan_active13).2
theorem wb15_scan_active15 : scanOk active15 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active15 : valid rows active15 wb15 = true := (scan_valid_pairs rows active15 wb15 wb15q wb15_scan_active15).1
def wb16 : Weights := [(0,mw0),(2,mw1),(3,mw2),(4,mw3),(5,mw4),(6,mw5),(7,mw6),(8,mw6),(9,mw7),(10,mw7)]
def wb16q : List (ℤ × Form) := [(mw0,AlphaSmallPowerRowTable.r0.form),(mw1,AlphaSmallPowerRowTable.r2.form),(mw2,AlphaSmallPowerRowTable.r3.form),(mw3,AlphaSmallPowerRowTable.r4.form),(mw4,AlphaSmallPowerRowTable.r5.form),(mw5,AlphaSmallPowerRowTable.r6.form),(mw6,AlphaSmallPowerRowTable.r7.form),(mw6,AlphaSmallPowerRowTable.r8.form),(mw7,AlphaSmallPowerRowTable.r9.form),(mw7,AlphaSmallPowerRowTable.r10.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(14,mw6),(15,mw6),(17,mw7)]
def wb17q : List (ℤ × Form) := [(mw6,AlphaSmallPowerRowTable.r14.form),(mw6,AlphaSmallPowerRowTable.r15.form),(mw7,AlphaSmallPowerRowTable.r17.form)]
theorem wb17_scan_active16 : scanOk active16 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active16 : valid rows active16 wb17 = true := (scan_valid_pairs rows active16 wb17 wb17q wb17_scan_active16).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows active16 wb17 wb17q wb17_scan_active16).2
theorem wb17_scan_active17 : scanOk active17 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active17 : valid rows active17 wb17 = true := (scan_valid_pairs rows active17 wb17 wb17q wb17_scan_active17).1
theorem wb17_scan_active18 : scanOk active18 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active18 : valid rows active18 wb17 = true := (scan_valid_pairs rows active18 wb17 wb17q wb17_scan_active18).1
theorem wb17_scan_active19 : scanOk active19 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active19 : valid rows active19 wb17 = true := (scan_valid_pairs rows active19 wb17 wb17q wb17_scan_active19).1
def wb18 : Weights := [(24,12)]
def wb18q : List (ℤ × Form) := [(12,AlphaSmallPowerRowTable.r24.form)]
theorem wb18_scan_active16 : scanOk active16 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active16 : valid rows active16 wb18 = true := (scan_valid_pairs rows active16 wb18 wb18q wb18_scan_active16).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows active16 wb18 wb18q wb18_scan_active16).2
theorem wb18_scan_active17 : scanOk active17 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active17 : valid rows active17 wb18 = true := (scan_valid_pairs rows active17 wb18 wb18q wb18_scan_active17).1
theorem wb18_scan_active18 : scanOk active18 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active18 : valid rows active18 wb18 = true := (scan_valid_pairs rows active18 wb18 wb18q wb18_scan_active18).1
theorem wb18_scan_active19 : scanOk active19 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active19 : valid rows active19 wb18 = true := (scan_valid_pairs rows active19 wb18 wb18q wb18_scan_active19).1
theorem wb18_scan_active20 : scanOk active20 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active20 : valid rows active20 wb18 = true := (scan_valid_pairs rows active20 wb18 wb18q wb18_scan_active20).1
theorem wb18_scan_active21 : scanOk active21 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active21 : valid rows active21 wb18 = true := (scan_valid_pairs rows active21 wb18 wb18q wb18_scan_active21).1
def wb19 : Weights := [(0,mw0),(2,mw1),(3,mw2),(4,mw3),(5,mw4),(6,mw5),(7,mw6),(8,mw6),(10,833918240529795),(11,mw6)]
def wb19q : List (ℤ × Form) := [(mw0,AlphaSmallPowerRowTable.r0.form),(mw1,AlphaSmallPowerRowTable.r2.form),(mw2,AlphaSmallPowerRowTable.r3.form),(mw3,AlphaSmallPowerRowTable.r4.form),(mw4,AlphaSmallPowerRowTable.r5.form),(mw5,AlphaSmallPowerRowTable.r6.form),(mw6,AlphaSmallPowerRowTable.r7.form),(mw6,AlphaSmallPowerRowTable.r8.form),(833918240529795,AlphaSmallPowerRowTable.r10.form),(mw6,AlphaSmallPowerRowTable.r11.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(14,mw6),(15,mw6),(18,mw6),(22,mw8)]
def wb20q : List (ℤ × Form) := [(mw6,AlphaSmallPowerRowTable.r14.form),(mw6,AlphaSmallPowerRowTable.r15.form),(mw6,AlphaSmallPowerRowTable.r18.form),(mw8,AlphaSmallPowerRowTable.r22.form)]
theorem wb20_scan_active20 : scanOk active20 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active20 : valid rows active20 wb20 = true := (scan_valid_pairs rows active20 wb20 wb20q wb20_scan_active20).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows active20 wb20 wb20q wb20_scan_active20).2
theorem wb20_scan_active21 : scanOk active21 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active21 : valid rows active21 wb20 = true := (scan_valid_pairs rows active21 wb20 wb20q wb20_scan_active21).1
def wb21 : Weights := [(24,96)]
def wb21q : List (ℤ × Form) := [(96,AlphaSmallPowerRowTable.r24.form)]
theorem wb21_scan_active22 : scanOk active22 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active22 : valid rows active22 wb21 = true := (scan_valid_pairs rows active22 wb21 wb21q wb21_scan_active22).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows active22 wb21 wb21q wb21_scan_active22).2
theorem wb21_scan_active23 : scanOk active23 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active23 : valid rows active23 wb21 = true := (scan_valid_pairs rows active23 wb21 wb21q wb21_scan_active23).1
def wb22 : Weights := [(0,mw10),(2,mw11),(3,mw12),(4,mw13),(5,mw14),(6,mw15),(7,mw16),(8,mw16),(9,mw17),(10,mw17)]
def wb22q : List (ℤ × Form) := [(mw10,AlphaSmallPowerRowTable.r0.form),(mw11,AlphaSmallPowerRowTable.r2.form),(mw12,AlphaSmallPowerRowTable.r3.form),(mw13,AlphaSmallPowerRowTable.r4.form),(mw14,AlphaSmallPowerRowTable.r5.form),(mw15,AlphaSmallPowerRowTable.r6.form),(mw16,AlphaSmallPowerRowTable.r7.form),(mw16,AlphaSmallPowerRowTable.r8.form),(mw17,AlphaSmallPowerRowTable.r9.form),(mw17,AlphaSmallPowerRowTable.r10.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(14,mw16),(15,mw16),(17,mw17)]
def wb23q : List (ℤ × Form) := [(mw16,AlphaSmallPowerRowTable.r14.form),(mw16,AlphaSmallPowerRowTable.r15.form),(mw17,AlphaSmallPowerRowTable.r17.form)]
theorem wb23_scan_active24 : scanOk active24 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active24 : valid rows active24 wb23 = true := (scan_valid_pairs rows active24 wb23 wb23q wb23_scan_active24).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows active24 wb23 wb23q wb23_scan_active24).2
theorem wb23_scan_active25 : scanOk active25 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active25 : valid rows active25 wb23 = true := (scan_valid_pairs rows active25 wb23 wb23q wb23_scan_active25).1
theorem wb23_scan_active26 : scanOk active26 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active26 : valid rows active26 wb23 = true := (scan_valid_pairs rows active26 wb23 wb23q wb23_scan_active26).1
theorem wb23_scan_active27 : scanOk active27 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active27 : valid rows active27 wb23 = true := (scan_valid_pairs rows active27 wb23 wb23q wb23_scan_active27).1
def wb24 : Weights := [(25,24)]
def wb24q : List (ℤ × Form) := [(24,AlphaSmallPowerRowTable.r25.form)]
theorem wb24_scan_active24 : scanOk active24 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active24 : valid rows active24 wb24 = true := (scan_valid_pairs rows active24 wb24 wb24q wb24_scan_active24).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows active24 wb24 wb24q wb24_scan_active24).2
theorem wb24_scan_active25 : scanOk active25 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active25 : valid rows active25 wb24 = true := (scan_valid_pairs rows active25 wb24 wb24q wb24_scan_active25).1
theorem wb24_scan_active26 : scanOk active26 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active26 : valid rows active26 wb24 = true := (scan_valid_pairs rows active26 wb24 wb24q wb24_scan_active26).1
theorem wb24_scan_active27 : scanOk active27 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active27 : valid rows active27 wb24 = true := (scan_valid_pairs rows active27 wb24 wb24q wb24_scan_active27).1
theorem wb24_scan_active28 : scanOk active28 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active28 : valid rows active28 wb24 = true := (scan_valid_pairs rows active28 wb24 wb24q wb24_scan_active28).1
theorem wb24_scan_active29 : scanOk active29 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active29 : valid rows active29 wb24 = true := (scan_valid_pairs rows active29 wb24 wb24q wb24_scan_active29).1
def wb25 : Weights := [(0,mw10),(2,mw11),(3,mw12),(4,mw13),(5,mw14),(6,mw15),(7,mw16),(8,mw16),(10,416946040849485),(11,mw16)]
def wb25q : List (ℤ × Form) := [(mw10,AlphaSmallPowerRowTable.r0.form),(mw11,AlphaSmallPowerRowTable.r2.form),(mw12,AlphaSmallPowerRowTable.r3.form),(mw13,AlphaSmallPowerRowTable.r4.form),(mw14,AlphaSmallPowerRowTable.r5.form),(mw15,AlphaSmallPowerRowTable.r6.form),(mw16,AlphaSmallPowerRowTable.r7.form),(mw16,AlphaSmallPowerRowTable.r8.form),(416946040849485,AlphaSmallPowerRowTable.r10.form),(mw16,AlphaSmallPowerRowTable.r11.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(14,mw16),(15,mw16),(18,mw16),(22,250167624509691)]
def wb26q : List (ℤ × Form) := [(mw16,AlphaSmallPowerRowTable.r14.form),(mw16,AlphaSmallPowerRowTable.r15.form),(mw16,AlphaSmallPowerRowTable.r18.form),(250167624509691,AlphaSmallPowerRowTable.r22.form)]
theorem wb26_scan_active28 : scanOk active28 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active28 : valid rows active28 wb26 = true := (scan_valid_pairs rows active28 wb26 wb26q wb26_scan_active28).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows active28 wb26 wb26q wb26_scan_active28).2
theorem wb26_scan_active29 : scanOk active29 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active29 : valid rows active29 wb26 = true := (scan_valid_pairs rows active29 wb26 wb26q wb26_scan_active29).1
def wb27 : Weights := [(25,192)]
def wb27q : List (ℤ × Form) := [(192,AlphaSmallPowerRowTable.r25.form)]
theorem wb27_scan_active30 : scanOk active30 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active30 : valid rows active30 wb27 = true := (scan_valid_pairs rows active30 wb27 wb27q wb27_scan_active30).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows active30 wb27 wb27q wb27_scan_active30).2
theorem wb27_scan_active31 : scanOk active31 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active31 : valid rows active31 wb27 = true := (scan_valid_pairs rows active31 wb27 wb27q wb27_scan_active31).1
def wb28 : Weights := [(0,mw19),(2,mw20),(3,mw21),(4,mw22),(5,mw23),(6,mw24),(7,mw25),(8,mw25),(9,mw26),(10,mw26)]
def wb28q : List (ℤ × Form) := [(mw19,AlphaSmallPowerRowTable.r0.form),(mw20,AlphaSmallPowerRowTable.r2.form),(mw21,AlphaSmallPowerRowTable.r3.form),(mw22,AlphaSmallPowerRowTable.r4.form),(mw23,AlphaSmallPowerRowTable.r5.form),(mw24,AlphaSmallPowerRowTable.r6.form),(mw25,AlphaSmallPowerRowTable.r7.form),(mw25,AlphaSmallPowerRowTable.r8.form),(mw26,AlphaSmallPowerRowTable.r9.form),(mw26,AlphaSmallPowerRowTable.r10.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(14,mw25),(15,mw25),(17,mw26)]
def wb29q : List (ℤ × Form) := [(mw25,AlphaSmallPowerRowTable.r14.form),(mw25,AlphaSmallPowerRowTable.r15.form),(mw26,AlphaSmallPowerRowTable.r17.form)]
theorem wb29_scan_active32 : scanOk active32 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active32 : valid rows active32 wb29 = true := (scan_valid_pairs rows active32 wb29 wb29q wb29_scan_active32).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows active32 wb29 wb29q wb29_scan_active32).2
theorem wb29_scan_active33 : scanOk active33 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active33 : valid rows active33 wb29 = true := (scan_valid_pairs rows active33 wb29 wb29q wb29_scan_active33).1
theorem wb29_scan_active34 : scanOk active34 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active34 : valid rows active34 wb29 = true := (scan_valid_pairs rows active34 wb29 wb29q wb29_scan_active34).1
theorem wb29_scan_active35 : scanOk active35 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active35 : valid rows active35 wb29 = true := (scan_valid_pairs rows active35 wb29 wb29q wb29_scan_active35).1
def wb30 : Weights := [(26,12)]
def wb30q : List (ℤ × Form) := [(12,AlphaSmallPowerRowTable.r26.form)]
theorem wb30_scan_active32 : scanOk active32 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active32 : valid rows active32 wb30 = true := (scan_valid_pairs rows active32 wb30 wb30q wb30_scan_active32).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows active32 wb30 wb30q wb30_scan_active32).2
theorem wb30_scan_active33 : scanOk active33 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active33 : valid rows active33 wb30 = true := (scan_valid_pairs rows active33 wb30 wb30q wb30_scan_active33).1
theorem wb30_scan_active34 : scanOk active34 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active34 : valid rows active34 wb30 = true := (scan_valid_pairs rows active34 wb30 wb30q wb30_scan_active34).1
theorem wb30_scan_active35 : scanOk active35 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active35 : valid rows active35 wb30 = true := (scan_valid_pairs rows active35 wb30 wb30q wb30_scan_active35).1
theorem wb30_scan_active36 : scanOk active36 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active36 : valid rows active36 wb30 = true := (scan_valid_pairs rows active36 wb30 wb30q wb30_scan_active36).1
theorem wb30_scan_active37 : scanOk active37 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active37 : valid rows active37 wb30 = true := (scan_valid_pairs rows active37 wb30 wb30q wb30_scan_active37).1
def wb31 : Weights := [(0,mw19),(2,mw20),(3,mw21),(4,mw22),(5,mw23),(6,mw24),(7,mw25),(8,mw25),(10,1667836470380445),(11,mw25)]
def wb31q : List (ℤ × Form) := [(mw19,AlphaSmallPowerRowTable.r0.form),(mw20,AlphaSmallPowerRowTable.r2.form),(mw21,AlphaSmallPowerRowTable.r3.form),(mw22,AlphaSmallPowerRowTable.r4.form),(mw23,AlphaSmallPowerRowTable.r5.form),(mw24,AlphaSmallPowerRowTable.r6.form),(mw25,AlphaSmallPowerRowTable.r7.form),(mw25,AlphaSmallPowerRowTable.r8.form),(1667836470380445,AlphaSmallPowerRowTable.r10.form),(mw25,AlphaSmallPowerRowTable.r11.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(14,mw25),(15,mw25),(18,mw25),(22,mw27)]
def wb32q : List (ℤ × Form) := [(mw25,AlphaSmallPowerRowTable.r14.form),(mw25,AlphaSmallPowerRowTable.r15.form),(mw25,AlphaSmallPowerRowTable.r18.form),(mw27,AlphaSmallPowerRowTable.r22.form)]
theorem wb32_scan_active36 : scanOk active36 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active36 : valid rows active36 wb32 = true := (scan_valid_pairs rows active36 wb32 wb32q wb32_scan_active36).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows active36 wb32 wb32q wb32_scan_active36).2
theorem wb32_scan_active37 : scanOk active37 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active37 : valid rows active37 wb32 = true := (scan_valid_pairs rows active37 wb32 wb32q wb32_scan_active37).1
def wb33 : Weights := [(26,96)]
def wb33q : List (ℤ × Form) := [(96,AlphaSmallPowerRowTable.r26.form)]
theorem wb33_scan_active38 : scanOk active38 rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_active38 : valid rows active38 wb33 = true := (scan_valid_pairs rows active38 wb33 wb33q wb33_scan_active38).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows active38 wb33 wb33q wb33_scan_active38).2
theorem wb33_scan_active39 : scanOk active39 rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_active39 : valid rows active39 wb33 = true := (scan_valid_pairs rows active39 wb33 wb33q wb33_scan_active39).1
def wb34 : Weights := [(0,mw29),(2,mw30),(3,mw31),(4,mw32),(5,mw33),(6,mw34),(7,mw35),(8,mw35),(9,mw36),(10,mw36)]
def wb34q : List (ℤ × Form) := [(mw29,AlphaSmallPowerRowTable.r0.form),(mw30,AlphaSmallPowerRowTable.r2.form),(mw31,AlphaSmallPowerRowTable.r3.form),(mw32,AlphaSmallPowerRowTable.r4.form),(mw33,AlphaSmallPowerRowTable.r5.form),(mw34,AlphaSmallPowerRowTable.r6.form),(mw35,AlphaSmallPowerRowTable.r7.form),(mw35,AlphaSmallPowerRowTable.r8.form),(mw36,AlphaSmallPowerRowTable.r9.form),(mw36,AlphaSmallPowerRowTable.r10.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(14,mw35),(15,mw35),(17,mw36)]
def wb35q : List (ℤ × Form) := [(mw35,AlphaSmallPowerRowTable.r14.form),(mw35,AlphaSmallPowerRowTable.r15.form),(mw36,AlphaSmallPowerRowTable.r17.form)]
theorem wb35_scan_active40 : scanOk active40 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active40 : valid rows active40 wb35 = true := (scan_valid_pairs rows active40 wb35 wb35q wb35_scan_active40).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows active40 wb35 wb35q wb35_scan_active40).2
theorem wb35_scan_active41 : scanOk active41 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active41 : valid rows active41 wb35 = true := (scan_valid_pairs rows active41 wb35 wb35q wb35_scan_active41).1
theorem wb35_scan_active42 : scanOk active42 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active42 : valid rows active42 wb35 = true := (scan_valid_pairs rows active42 wb35 wb35q wb35_scan_active42).1
theorem wb35_scan_active43 : scanOk active43 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active43 : valid rows active43 wb35 = true := (scan_valid_pairs rows active43 wb35 wb35q wb35_scan_active43).1
def wb36 : Weights := [(27,4)]
def wb36q : List (ℤ × Form) := [(4,AlphaSmallPowerRowTable.r27.form)]
theorem wb36_scan_active40 : scanOk active40 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active40 : valid rows active40 wb36 = true := (scan_valid_pairs rows active40 wb36 wb36q wb36_scan_active40).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows active40 wb36 wb36q wb36_scan_active40).2
theorem wb36_scan_active41 : scanOk active41 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active41 : valid rows active41 wb36 = true := (scan_valid_pairs rows active41 wb36 wb36q wb36_scan_active41).1
theorem wb36_scan_active42 : scanOk active42 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active42 : valid rows active42 wb36 = true := (scan_valid_pairs rows active42 wb36 wb36q wb36_scan_active42).1
theorem wb36_scan_active43 : scanOk active43 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active43 : valid rows active43 wb36 = true := (scan_valid_pairs rows active43 wb36 wb36q wb36_scan_active43).1
theorem wb36_scan_active44 : scanOk active44 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active44 : valid rows active44 wb36 = true := (scan_valid_pairs rows active44 wb36 wb36q wb36_scan_active44).1
theorem wb36_scan_active45 : scanOk active45 rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_active45 : valid rows active45 wb36 = true := (scan_valid_pairs rows active45 wb36 wb36q wb36_scan_active45).1
def wb37 : Weights := [(0,mw29),(2,mw30),(3,mw31),(4,mw32),(5,mw33),(6,mw34),(7,mw35),(8,mw35),(10,555928050906265),(11,mw35)]
def wb37q : List (ℤ × Form) := [(mw29,AlphaSmallPowerRowTable.r0.form),(mw30,AlphaSmallPowerRowTable.r2.form),(mw31,AlphaSmallPowerRowTable.r3.form),(mw32,AlphaSmallPowerRowTable.r4.form),(mw33,AlphaSmallPowerRowTable.r5.form),(mw34,AlphaSmallPowerRowTable.r6.form),(mw35,AlphaSmallPowerRowTable.r7.form),(mw35,AlphaSmallPowerRowTable.r8.form),(555928050906265,AlphaSmallPowerRowTable.r10.form),(mw35,AlphaSmallPowerRowTable.r11.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(14,mw35),(15,mw35),(18,mw35),(22,333556830543759)]
def wb38q : List (ℤ × Form) := [(mw35,AlphaSmallPowerRowTable.r14.form),(mw35,AlphaSmallPowerRowTable.r15.form),(mw35,AlphaSmallPowerRowTable.r18.form),(333556830543759,AlphaSmallPowerRowTable.r22.form)]
theorem wb38_scan_active44 : scanOk active44 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active44 : valid rows active44 wb38 = true := (scan_valid_pairs rows active44 wb38 wb38q wb38_scan_active44).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows active44 wb38 wb38q wb38_scan_active44).2
theorem wb38_scan_active45 : scanOk active45 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active45 : valid rows active45 wb38 = true := (scan_valid_pairs rows active45 wb38 wb38q wb38_scan_active45).1
def wb39 : Weights := [(27,32)]
def wb39q : List (ℤ × Form) := [(32,AlphaSmallPowerRowTable.r27.form)]
theorem wb39_scan_active46 : scanOk active46 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active46 : valid rows active46 wb39 = true := (scan_valid_pairs rows active46 wb39 wb39q wb39_scan_active46).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows active46 wb39 wb39q wb39_scan_active46).2
theorem wb39_scan_active47 : scanOk active47 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active47 : valid rows active47 wb39 = true := (scan_valid_pairs rows active47 wb39 wb39q wb39_scan_active47).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    3555168717 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    3555168717 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active1⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    3555168717 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active2⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active3 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    3555168717 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active3⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (wb4 ++ (wb5))
    (wb4q ++ (wb5q))
    3555168289 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active4⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active5 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (wb6 ++ (wb7))
    (wb6q ++ (wb7q))
    3555168289 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, wb7_valid_active5⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (wb4 ++ (wb5))
    (wb4q ++ (wb5q))
    3555168289 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active6⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active7 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (wb6 ++ (wb7))
    (wb6q ++ (wb7q))
    3555168289 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, wb7_valid_active7⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active8 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (wb8 ++ (wb9))
    (wb8q ++ (wb9q))
    1777980495 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active8⟩)
    (by simp only [pairs_append, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active9 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (wb10 ++ (wb11))
    (wb10q ++ (wb11q))
    1777980495 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active9⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active10 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (wb8 ++ (wb9))
    (wb8q ++ (wb9q))
    1777980495 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active10⟩)
    (by simp only [pairs_append, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active11 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (wb10 ++ (wb11))
    (wb10q ++ (wb11q))
    1777980495 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active11⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active12 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (wb12 ++ (wb13))
    (wb12q ++ (wb13q))
    1777980283 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active12⟩)
    (by simp only [pairs_append, wb12q_eq, wb13q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active13 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (wb14 ++ (wb15))
    (wb14q ++ (wb15q))
    1777980283 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, wb15_valid_active13⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active14 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (wb12 ++ (wb13))
    (wb12q ++ (wb13q))
    1777980283 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active14⟩)
    (by simp only [pairs_append, wb12q_eq, wb13q_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active15 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (wb14 ++ (wb15))
    (wb14q ++ (wb15q))
    1777980283 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, wb15_valid_active15⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active16 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    16323114329839619653 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active16, wb18_valid_active16⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active17 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    16323114329839619653 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active17, wb18_valid_active17⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active18 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    16323114329839619653 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active18, wb18_valid_active18⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active19 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    16323114329839619653 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active19, wb18_valid_active19⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active20 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (wb19 ++ (wb20 ++ (wb18)))
    (wb19q ++ (wb20q ++ (wb18q)))
    16322780762543407735 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active20, wb18_valid_active20⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb18q_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active21 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (wb19 ++ (wb20 ++ (wb18)))
    (wb19q ++ (wb20q ++ (wb18q)))
    16322780762543407735 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active21, wb18_valid_active21⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb18q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,23423313211023936),(2,5344596791137472),(3,5344297833575744),(4,-17043012836925600),(5,23411872195069824),(6,302486566094136),(7,mw9),(10,5337076739390688),(11,2334971073483426)]
private def b0wq : List (ℤ × Form) := [(23423313211023936,AlphaSmallPowerRowTable.r0.form),(5344596791137472,AlphaSmallPowerRowTable.r2.form),(5344297833575744,AlphaSmallPowerRowTable.r3.form),(-17043012836925600,AlphaSmallPowerRowTable.r4.form),(23411872195069824,AlphaSmallPowerRowTable.r5.form),(302486566094136,AlphaSmallPowerRowTable.r6.form),(mw9,AlphaSmallPowerRowTable.r7.form),(5337076739390688,AlphaSmallPowerRowTable.r10.form),(2334971073483426,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(12,-1000701888635754),(13,mw7),(15,mw9),(19,mw9),(21,mw6),(22,3836023906437057)]
private def b1wq : List (ℤ × Form) := [(-1000701888635754,AlphaSmallPowerRowTable.r12.form),(mw7,AlphaSmallPowerRowTable.r13.form),(mw9,AlphaSmallPowerRowTable.r15.form),(mw9,AlphaSmallPowerRowTable.r19.form),(mw6,AlphaSmallPowerRowTable.r21.form),(3836023906437057,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    9808202295490535456 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22, wb21_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,23423313211023936),(2,5344596791137472),(3,5344297833575744),(4,-17043012836925600),(5,23411872195069824),(6,302486566094136),(7,mw9),(8,mw9),(10,5337076739390688),(11,1834620129165549)]
private def b0wq : List (ℤ × Form) := [(23423313211023936,AlphaSmallPowerRowTable.r0.form),(5344596791137472,AlphaSmallPowerRowTable.r2.form),(5344297833575744,AlphaSmallPowerRowTable.r3.form),(-17043012836925600,AlphaSmallPowerRowTable.r4.form),(23411872195069824,AlphaSmallPowerRowTable.r5.form),(302486566094136,AlphaSmallPowerRowTable.r6.form),(mw9,AlphaSmallPowerRowTable.r7.form),(mw9,AlphaSmallPowerRowTable.r8.form),(5337076739390688,AlphaSmallPowerRowTable.r10.form),(1834620129165549,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active23 : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active23 : valid rows active23 b0w = true := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).2
private def b1w : Weights := [(12,-1000701888635754),(13,mw7),(15,mw9),(20,mw8),(21,mw6),(22,3836023906437057)]
private def b1wq : List (ℤ × Form) := [(-1000701888635754,AlphaSmallPowerRowTable.r12.form),(mw7,AlphaSmallPowerRowTable.r13.form),(mw9,AlphaSmallPowerRowTable.r15.form),(mw8,AlphaSmallPowerRowTable.r20.form),(mw6,AlphaSmallPowerRowTable.r21.form),(3836023906437057,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active23 : scanOk active23 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active23 : valid rows active23 b1w = true := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    9808202295490535456 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active23, b1w_valid_active23, wb21_valid_active23⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active24 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    8223859286411720395 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active24, wb24_valid_active24⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active25 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    8223859286411720395 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active25, wb24_valid_active25⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active26 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    8223859286411720395 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active26, wb24_valid_active26⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active27 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    8223859286411720395 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active27, wb24_valid_active27⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active28 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 (wb25 ++ (wb26 ++ (wb24)))
    (wb25q ++ (wb26q ++ (wb24q)))
    8223692507995380601 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb25 wb25_valid_common, wb26_valid_active28, wb24_valid_active28⟩)
    (by simp only [pairs_append, wb25q_eq, wb26q_eq, wb24q_eq])
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active29 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 (wb25 ++ (wb26 ++ (wb24)))
    (wb25q ++ (wb26q ++ (wb24q)))
    8223692507995380601 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb25 wb25_valid_common, wb26_valid_active29, wb24_valid_active29⟩)
    (by simp only [pairs_append, wb25q_eq, wb26q_eq, wb24q_eq])
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,11711641458585600),(2,2671492603771328),(3,2671182611472512),(4,-8521495397295936),(5,11706081471718464),(6,150982252373352),(7,mw18),(10,2668454661436704),(11,1167448914378558)]
private def b0wq : List (ℤ × Form) := [(11711641458585600,AlphaSmallPowerRowTable.r0.form),(2671492603771328,AlphaSmallPowerRowTable.r2.form),(2671182611472512,AlphaSmallPowerRowTable.r3.form),(-8521495397295936,AlphaSmallPowerRowTable.r4.form),(11706081471718464,AlphaSmallPowerRowTable.r5.form),(150982252373352,AlphaSmallPowerRowTable.r6.form),(mw18,AlphaSmallPowerRowTable.r7.form),(2668454661436704,AlphaSmallPowerRowTable.r10.form),(1167448914378558,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active30 : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active30 : valid rows active30 b0w = true := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).2
private def b1w : Weights := [(12,-500335249019382),(13,mw17),(15,mw18),(19,mw18),(21,mw16),(22,1917951787907631)]
private def b1wq : List (ℤ × Form) := [(-500335249019382,AlphaSmallPowerRowTable.r12.form),(mw17,AlphaSmallPowerRowTable.r13.form),(mw18,AlphaSmallPowerRowTable.r15.form),(mw18,AlphaSmallPowerRowTable.r19.form),(mw16,AlphaSmallPowerRowTable.r21.form),(1917951787907631,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active30 : scanOk active30 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active30 : valid rows active30 b1w = true := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 (b0w ++ (b1w ++ (wb27)))
    (b0wq ++ (b1wq ++ (wb27q)))
    5404412416646510816 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active30, b1w_valid_active30, wb27_valid_active30⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb27q_eq])
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,11711641458585600),(2,2671492603771328),(3,2671182611472512),(4,-8521495397295936),(5,11706081471718464),(6,150982252373352),(7,mw18),(8,mw18),(10,2668454661436704),(11,917281289868867)]
private def b0wq : List (ℤ × Form) := [(11711641458585600,AlphaSmallPowerRowTable.r0.form),(2671492603771328,AlphaSmallPowerRowTable.r2.form),(2671182611472512,AlphaSmallPowerRowTable.r3.form),(-8521495397295936,AlphaSmallPowerRowTable.r4.form),(11706081471718464,AlphaSmallPowerRowTable.r5.form),(150982252373352,AlphaSmallPowerRowTable.r6.form),(mw18,AlphaSmallPowerRowTable.r7.form),(mw18,AlphaSmallPowerRowTable.r8.form),(2668454661436704,AlphaSmallPowerRowTable.r10.form),(917281289868867,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active31 : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active31 : valid rows active31 b0w = true := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).2
private def b1w : Weights := [(12,-500335249019382),(13,mw17),(15,mw18),(20,250167624509691),(21,mw16),(22,1917951787907631)]
private def b1wq : List (ℤ × Form) := [(-500335249019382,AlphaSmallPowerRowTable.r12.form),(mw17,AlphaSmallPowerRowTable.r13.form),(mw18,AlphaSmallPowerRowTable.r15.form),(250167624509691,AlphaSmallPowerRowTable.r20.form),(mw16,AlphaSmallPowerRowTable.r21.form),(1917951787907631,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active31 : scanOk active31 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active31 : valid rows active31 b1w = true := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 (b0w ++ (b1w ++ (wb27)))
    (b0wq ++ (b1wq ++ (wb27q)))
    5404412416646510816 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active31, b1w_valid_active31, wb27_valid_active31⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb27q_eq])
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active32 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 (wb28 ++ (wb29 ++ (wb30)))
    (wb28q ++ (wb29q ++ (wb30q)))
    32646228447057991963 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb28 wb28_valid_common, wb29_valid_active32, wb30_valid_active32⟩)
    (by simp only [pairs_append, wb28q_eq, wb29q_eq, wb30q_eq])
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active33 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 (wb28 ++ (wb29 ++ (wb30)))
    (wb28q ++ (wb29q ++ (wb30q)))
    32646228447057991963 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb28 wb28_valid_common, wb29_valid_active33, wb30_valid_active33⟩)
    (by simp only [pairs_append, wb28q_eq, wb29q_eq, wb30q_eq])
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active34 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 (wb28 ++ (wb29 ++ (wb30)))
    (wb28q ++ (wb29q ++ (wb30q)))
    32646228447057991963 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb28 wb28_valid_common, wb29_valid_active34, wb30_valid_active34⟩)
    (by simp only [pairs_append, wb28q_eq, wb29q_eq, wb30q_eq])
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active35 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 (wb28 ++ (wb29 ++ (wb30)))
    (wb28q ++ (wb29q ++ (wb30q)))
    32646228447057991963 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb28 wb28_valid_common, wb29_valid_active35, wb30_valid_active35⟩)
    (by simp only [pairs_append, wb28q_eq, wb29q_eq, wb30q_eq])
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active36 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 (wb31 ++ (wb32 ++ (wb30)))
    (wb31q ++ (wb32q ++ (wb30q)))
    32645561312469839785 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active36, wb30_valid_active36⟩)
    (by simp only [pairs_append, wb31q_eq, wb32q_eq, wb30q_eq])
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active37 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 (wb31 ++ (wb32 ++ (wb30)))
    (wb31q ++ (wb32q ++ (wb30q)))
    32645561312469839785 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active37, wb30_valid_active37⟩)
    (by simp only [pairs_append, wb31q_eq, wb32q_eq, wb30q_eq])
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,46846626122108736),(2,10689193513840448),(3,10688595598716992),(4,-34086025455610272),(5,46823744090350848),(6,604973128302984),(7,mw28),(10,10674153410434848),(11,4669942117065246)]
private def b0wq : List (ℤ × Form) := [(46846626122108736,AlphaSmallPowerRowTable.r0.form),(10689193513840448,AlphaSmallPowerRowTable.r2.form),(10688595598716992,AlphaSmallPowerRowTable.r3.form),(-34086025455610272,AlphaSmallPowerRowTable.r4.form),(46823744090350848,AlphaSmallPowerRowTable.r5.form),(604973128302984,AlphaSmallPowerRowTable.r6.form),(mw28,AlphaSmallPowerRowTable.r7.form),(10674153410434848,AlphaSmallPowerRowTable.r10.form),(4669942117065246,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active38 : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active38 : valid rows active38 b0w = true := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).2
private def b1w : Weights := [(12,-2001403764456534),(13,mw26),(15,mw28),(19,mw28),(21,mw25),(22,7672047763750047)]
private def b1wq : List (ℤ × Form) := [(-2001403764456534,AlphaSmallPowerRowTable.r12.form),(mw26,AlphaSmallPowerRowTable.r13.form),(mw28,AlphaSmallPowerRowTable.r15.form),(mw28,AlphaSmallPowerRowTable.r19.form),(mw25,AlphaSmallPowerRowTable.r21.form),(7672047763750047,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active38 : scanOk active38 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active38 : valid rows active38 b1w = true := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 (b0w ++ (b1w ++ (wb33)))
    (b0wq ++ (b1wq ++ (wb33q)))
    19616404436675934176 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active38, b1w_valid_active38, wb33_valid_active38⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb33q_eq])
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,46846626122108736),(2,10689193513840448),(3,10688595598716992),(4,-34086025455610272),(5,46823744090350848),(6,604973128302984),(7,mw28),(8,mw28),(10,10674153410434848),(11,3669240234836979)]
private def b0wq : List (ℤ × Form) := [(46846626122108736,AlphaSmallPowerRowTable.r0.form),(10689193513840448,AlphaSmallPowerRowTable.r2.form),(10688595598716992,AlphaSmallPowerRowTable.r3.form),(-34086025455610272,AlphaSmallPowerRowTable.r4.form),(46823744090350848,AlphaSmallPowerRowTable.r5.form),(604973128302984,AlphaSmallPowerRowTable.r6.form),(mw28,AlphaSmallPowerRowTable.r7.form),(mw28,AlphaSmallPowerRowTable.r8.form),(10674153410434848,AlphaSmallPowerRowTable.r10.form),(3669240234836979,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active39 : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active39 : valid rows active39 b0w = true := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).2
private def b1w : Weights := [(12,-2001403764456534),(13,mw26),(15,mw28),(20,mw27),(21,mw25),(22,7672047763750047)]
private def b1wq : List (ℤ × Form) := [(-2001403764456534,AlphaSmallPowerRowTable.r12.form),(mw26,AlphaSmallPowerRowTable.r13.form),(mw28,AlphaSmallPowerRowTable.r15.form),(mw27,AlphaSmallPowerRowTable.r20.form),(mw25,AlphaSmallPowerRowTable.r21.form),(7672047763750047,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active39 : scanOk active39 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active39 : valid rows active39 b1w = true := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 (b0w ++ (b1w ++ (wb33)))
    (b0wq ++ (b1wq ++ (wb33q)))
    19616404436675934176 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active39, b1w_valid_active39, wb33_valid_active39⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb33q_eq])
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active40 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 (wb34 ++ (wb35 ++ (wb36)))
    (wb34q ++ (wb35q ++ (wb36q)))
    10965145644341878079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb34 wb34_valid_common, wb35_valid_active40, wb36_valid_active40⟩)
    (by simp only [pairs_append, wb34q_eq, wb35q_eq, wb36q_eq])
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active41 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 (wb34 ++ (wb35 ++ (wb36)))
    (wb34q ++ (wb35q ++ (wb36q)))
    10965145644341878079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb34 wb34_valid_common, wb35_valid_active41, wb36_valid_active41⟩)
    (by simp only [pairs_append, wb34q_eq, wb35q_eq, wb36q_eq])
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active42 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 (wb34 ++ (wb35 ++ (wb36)))
    (wb34q ++ (wb35q ++ (wb36q)))
    10965145644341878079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb34 wb34_valid_common, wb35_valid_active42, wb36_valid_active42⟩)
    (by simp only [pairs_append, wb34q_eq, wb35q_eq, wb36q_eq])
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active43 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 (wb34 ++ (wb35 ++ (wb36)))
    (wb34q ++ (wb35q ++ (wb36q)))
    10965145644341878079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb34 wb34_valid_common, wb35_valid_active43, wb36_valid_active43⟩)
    (by simp only [pairs_append, wb34q_eq, wb35q_eq, wb36q_eq])
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active44 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 (wb37 ++ (wb38 ++ (wb36)))
    (wb37q ++ (wb38q ++ (wb36q)))
    10964923273121515573 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb37 wb37_valid_common, wb38_valid_active44, wb36_valid_active44⟩)
    (by simp only [pairs_append, wb37q_eq, wb38q_eq, wb36q_eq])
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active45 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 (wb37 ++ (wb38 ++ (wb36)))
    (wb37q ++ (wb38q ++ (wb36q)))
    10964923273121515573 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb37 wb37_valid_common, wb38_valid_active45, wb36_valid_active45⟩)
    (by simp only [pairs_append, wb37q_eq, wb38q_eq, wb36q_eq])
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,15615521844801088),(2,3561990115550272),(3,3561576792485184),(4,-11361993790314272),(5,15608108529028352),(6,201309668536040),(7,mw37),(10,3557939525800096),(11,1556598542537542)]
private def b0wq : List (ℤ × Form) := [(15615521844801088,AlphaSmallPowerRowTable.r0.form),(3561990115550272,AlphaSmallPowerRowTable.r2.form),(3561576792485184,AlphaSmallPowerRowTable.r3.form),(-11361993790314272,AlphaSmallPowerRowTable.r4.form),(15608108529028352,AlphaSmallPowerRowTable.r5.form),(201309668536040,AlphaSmallPowerRowTable.r6.form),(mw37,AlphaSmallPowerRowTable.r7.form),(3557939525800096,AlphaSmallPowerRowTable.r10.form),(1556598542537542,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active46 : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active46 : valid rows active46 b0w = true := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).2
private def b1w : Weights := [(12,-667113661087518),(13,mw36),(15,mw37),(19,mw37),(21,mw35),(22,2557269034168819)]
private def b1wq : List (ℤ × Form) := [(-667113661087518,AlphaSmallPowerRowTable.r12.form),(mw36,AlphaSmallPowerRowTable.r13.form),(mw37,AlphaSmallPowerRowTable.r15.form),(mw37,AlphaSmallPowerRowTable.r19.form),(mw35,AlphaSmallPowerRowTable.r21.form),(2557269034168819,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active46 : scanOk active46 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active46 : valid rows active46 b1w = true := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 (b0w ++ (b1w ++ (wb39)))
    (b0wq ++ (b1wq ++ (wb39q)))
    7205883170760302176 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active46, b1w_valid_active46, wb39_valid_active46⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb39q_eq])
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,15615521844801088),(2,3561990115550272),(3,3561576792485184),(4,-11361993790314272),(5,15608108529028352),(6,201309668536040),(7,mw37),(8,mw37),(10,3557939525800096),(11,1223041711993783)]
private def b0wq : List (ℤ × Form) := [(15615521844801088,AlphaSmallPowerRowTable.r0.form),(3561990115550272,AlphaSmallPowerRowTable.r2.form),(3561576792485184,AlphaSmallPowerRowTable.r3.form),(-11361993790314272,AlphaSmallPowerRowTable.r4.form),(15608108529028352,AlphaSmallPowerRowTable.r5.form),(201309668536040,AlphaSmallPowerRowTable.r6.form),(mw37,AlphaSmallPowerRowTable.r7.form),(mw37,AlphaSmallPowerRowTable.r8.form),(3557939525800096,AlphaSmallPowerRowTable.r10.form),(1223041711993783,AlphaSmallPowerRowTable.r11.form)]
private theorem b0w_scan_active47 : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active47 : valid rows active47 b0w = true := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).2
private def b1w : Weights := [(12,-667113661087518),(13,mw36),(15,mw37),(20,333556830543759),(21,mw35),(22,2557269034168819)]
private def b1wq : List (ℤ × Form) := [(-667113661087518,AlphaSmallPowerRowTable.r12.form),(mw36,AlphaSmallPowerRowTable.r13.form),(mw37,AlphaSmallPowerRowTable.r15.form),(333556830543759,AlphaSmallPowerRowTable.r20.form),(mw35,AlphaSmallPowerRowTable.r21.form),(2557269034168819,AlphaSmallPowerRowTable.r22.form)]
private theorem b1w_scan_active47 : scanOk active47 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active47 : valid rows active47 b1w = true := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 (b0w ++ (b1w ++ (wb39)))
    (b0wq ++ (b1wq ++ (wb39q)))
    7205883170760302176 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active47, b1w_valid_active47, wb39_valid_active47⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb39q_eq])
    (by decide +kernel)
end case47
end alphaSmallPower
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaSmallPower

-- merged module BetaKernelAlphaSmallPowerRows
section Merged_BetaKernelAlphaSmallPowerRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
open AlphaSmallPowerRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaSmallPower.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaSmallPower.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaSmallPower.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaSmallPower.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaSmallPower.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaSmallPower.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaSmallPower.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaSmallPower.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaSmallPower.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaSmallPower.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaSmallPower.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaSmallPower.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaSmallPower.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaSmallPower.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 19)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaSmallPower.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) ≤ (((2 : ℚ) * (x 10)) + (x 19) + ((x 15) / (2 : ℚ)) + ((10 : ℚ) * (x 3))))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaSmallPower.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaSmallPower.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaSmallPower.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaSmallPower.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaSmallPower.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaSmallPower.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaSmallPower.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaSmallPower.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaSmallPower.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaSmallPower.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaSmallPower.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaSmallPower.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaSmallPower.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
structure NativeRows (x : ℕ → ℚ) : Prop where
  row0 : Predicate0 x
  row1 : Predicate1 x
  row2 : Predicate2 x
  row3 : Predicate3 x
  row4 : Predicate4 x
  row5 : Predicate5 x
  row6 : Predicate6 x
  row7 : Predicate7 x
  row8 : Predicate8 x
  row9 : Predicate9 x
  row10 : Predicate10 x
  row11 : Predicate11 x
  row12 : Predicate12 x
  row13 : Predicate13 x
  row14 : Predicate14 x
  row15 : Predicate15 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate16 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate17 x ∨ Predicate22 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate23 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate23 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate24 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate24 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate25 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate25 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate26 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate26 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate27 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate27 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i := by
    suffices proof : ∀ i : Fin 16, BetaKernel.alphaSmallPower.Holds x i.val by
      exact fun i hi => proof ⟨i,hi⟩
    intro i
    fin_cases i
    · exact predicate0 x hx source.row0
    · exact predicate1 x hx source.row1
    · exact predicate2 x hx source.row2
    · exact predicate3 x hx source.row3
    · exact predicate4 x hx source.row4
    · exact predicate5 x hx source.row5
    · exact predicate6 x hx source.row6
    · exact predicate7 x hx source.row7
    · exact predicate8 x hx source.row8
    · exact predicate9 x hx source.row9
    · exact predicate10 x hx source.row10
    · exact predicate11 x hx source.row11
    · exact predicate12 x hx source.row12
    · exact predicate13 x hx source.row13
    · exact predicate14 x hx source.row14
    · exact predicate15 x hx source.row15
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u <;> rcases rows3 with v|v
  · exact exclude_case0 x hx rows p h u v
  · exact exclude_case1 x hx rows p h u v
  · exact exclude_case2 x hx rows p h u v
  · exact exclude_case3 x hx rows p h u v
  · exact exclude_case4 x hx rows p h u v
  · exact exclude_case5 x hx rows p h u v
  · exact exclude_case6 x hx rows p h u v
  · exact exclude_case7 x hx rows p h u v
  · exact exclude_case8 x hx rows p h u v
  · exact exclude_case9 x hx rows p h u v
  · exact exclude_case10 x hx rows p h u v
  · exact exclude_case11 x hx rows p h u v
  · exact exclude_case12 x hx rows p h u v
  · exact exclude_case13 x hx rows p h u v
  · exact exclude_case14 x hx rows p h u v
  · exact exclude_case15 x hx rows p h u v
  · exact exclude_case16 x hx rows p h u v
  · exact exclude_case17 x hx rows p h u v
  · exact exclude_case18 x hx rows p h u v
  · exact exclude_case19 x hx rows p h u v
  · exact exclude_case20 x hx rows p h u v
  · exact exclude_case21 x hx rows p h u v
  · exact exclude_case22 x hx rows p h u v
  · exact exclude_case23 x hx rows p h u v
  · exact exclude_case24 x hx rows p h u v
  · exact exclude_case25 x hx rows p h u v
  · exact exclude_case26 x hx rows p h u v
  · exact exclude_case27 x hx rows p h u v
  · exact exclude_case28 x hx rows p h u v
  · exact exclude_case29 x hx rows p h u v
  · exact exclude_case30 x hx rows p h u v
  · exact exclude_case31 x hx rows p h u v
  · exact exclude_case32 x hx rows p h u v
  · exact exclude_case33 x hx rows p h u v
  · exact exclude_case34 x hx rows p h u v
  · exact exclude_case35 x hx rows p h u v
  · exact exclude_case36 x hx rows p h u v
  · exact exclude_case37 x hx rows p h u v
  · exact exclude_case38 x hx rows p h u v
  · exact exclude_case39 x hx rows p h u v
  · exact exclude_case40 x hx rows p h u v
  · exact exclude_case41 x hx rows p h u v
  · exact exclude_case42 x hx rows p h u v
  · exact exclude_case43 x hx rows p h u v
  · exact exclude_case44 x hx rows p h u v
  · exact exclude_case45 x hx rows p h u v
  · exact exclude_case46 x hx rows p h u v
  · exact exclude_case47 x hx rows p h u v
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower

end Merged_BetaKernelAlphaSmallPowerRows
