import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaNonzeroCross
section Merged_BetaKernelAlphaNonzeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaNonzeroCrossRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 524288 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 4 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 1048576 (n 0 (n (-6) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-2) z z) (n (-2) z z)))), .le⟩
def r17 : Row := ⟨(n 2097152 (n 0 (n (-14) z (n (-2) (n (-1) z z) z)) (n 0 z (n 2 z z))) (n 0 z (n 16 (n (-4) (n (-1) z z) z) (n 0 (n 2 z z) z)))), .le⟩
def r18 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r22 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r23 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r24 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r27 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r28 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r29 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r30 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end AlphaNonzeroCrossRowTable
namespace alphaNonzeroCross
open AlphaNonzeroCrossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19,20,21].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,19,20,22].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [18,19,21,23].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [18,19,22,23].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [18,19,21,24].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [18,19,22,24].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [18,20,21,25].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [18,20,22,25].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [18,21,23,25].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [18,22,23,25].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [18,21,24,25].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [18,22,24,25].contains i
def active12 (i : ℕ) : Bool := (i < 18) || [19,20,21,26].contains i
def active13 (i : ℕ) : Bool := (i < 18) || [19,20,22,26].contains i
def active14 (i : ℕ) : Bool := (i < 18) || [19,21,23,26].contains i
def active15 (i : ℕ) : Bool := (i < 18) || [19,22,23,26].contains i
def active16 (i : ℕ) : Bool := (i < 18) || [19,21,24,26].contains i
def active17 (i : ℕ) : Bool := (i < 18) || [19,22,24,26].contains i
def active18 (i : ℕ) : Bool := (i < 18) || [20,21,25,26].contains i
def active19 (i : ℕ) : Bool := (i < 18) || [20,22,25,26].contains i
def active20 (i : ℕ) : Bool := (i < 18) || [21,23,25,26].contains i
def active21 (i : ℕ) : Bool := (i < 18) || [22,23,25,26].contains i
def active22 (i : ℕ) : Bool := (i < 18) || [21,24,25,26].contains i
def active23 (i : ℕ) : Bool := (i < 18) || [22,24,25,26].contains i
def active24 (i : ℕ) : Bool := (i < 18) || [19,20,21,27].contains i
def active25 (i : ℕ) : Bool := (i < 18) || [19,20,22,27].contains i
def active26 (i : ℕ) : Bool := (i < 18) || [19,21,23,27].contains i
def active27 (i : ℕ) : Bool := (i < 18) || [19,22,23,27].contains i
def active28 (i : ℕ) : Bool := (i < 18) || [19,21,24,27].contains i
def active29 (i : ℕ) : Bool := (i < 18) || [19,22,24,27].contains i
def active30 (i : ℕ) : Bool := (i < 18) || [20,21,25,27].contains i
def active31 (i : ℕ) : Bool := (i < 18) || [20,22,25,27].contains i
def active32 (i : ℕ) : Bool := (i < 18) || [21,23,25,27].contains i
def active33 (i : ℕ) : Bool := (i < 18) || [22,23,25,27].contains i
def active34 (i : ℕ) : Bool := (i < 18) || [21,24,25,27].contains i
def active35 (i : ℕ) : Bool := (i < 18) || [22,24,25,27].contains i
def active36 (i : ℕ) : Bool := (i < 18) || [19,20,21,28].contains i
def active37 (i : ℕ) : Bool := (i < 18) || [19,20,22,28].contains i
def active38 (i : ℕ) : Bool := (i < 18) || [19,21,23,28].contains i
def active39 (i : ℕ) : Bool := (i < 18) || [19,22,23,28].contains i
def active40 (i : ℕ) : Bool := (i < 18) || [19,21,24,28].contains i
def active41 (i : ℕ) : Bool := (i < 18) || [19,22,24,28].contains i
def active42 (i : ℕ) : Bool := (i < 18) || [20,21,25,28].contains i
def active43 (i : ℕ) : Bool := (i < 18) || [20,22,25,28].contains i
def active44 (i : ℕ) : Bool := (i < 18) || [21,23,25,28].contains i
def active45 (i : ℕ) : Bool := (i < 18) || [22,23,25,28].contains i
def active46 (i : ℕ) : Bool := (i < 18) || [21,24,25,28].contains i
def active47 (i : ℕ) : Bool := (i < 18) || [22,24,25,28].contains i
def active48 (i : ℕ) : Bool := (i < 18) || [19,20,21,29].contains i
def active49 (i : ℕ) : Bool := (i < 18) || [19,20,22,29].contains i
def active50 (i : ℕ) : Bool := (i < 18) || [19,21,23,29].contains i
def active51 (i : ℕ) : Bool := (i < 18) || [19,22,23,29].contains i
def active52 (i : ℕ) : Bool := (i < 18) || [19,21,24,29].contains i
def active53 (i : ℕ) : Bool := (i < 18) || [19,22,24,29].contains i
def active54 (i : ℕ) : Bool := (i < 18) || [20,21,25,29].contains i
def active55 (i : ℕ) : Bool := (i < 18) || [20,22,25,29].contains i
def active56 (i : ℕ) : Bool := (i < 18) || [21,23,25,29].contains i
def active57 (i : ℕ) : Bool := (i < 18) || [22,23,25,29].contains i
def active58 (i : ℕ) : Bool := (i < 18) || [21,24,25,29].contains i
def active59 (i : ℕ) : Bool := (i < 18) || [22,24,25,29].contains i
def active60 (i : ℕ) : Bool := (i < 18) || [19,20,21,30].contains i
def active61 (i : ℕ) : Bool := (i < 18) || [19,20,22,30].contains i
def active62 (i : ℕ) : Bool := (i < 18) || [19,21,23,30].contains i
def active63 (i : ℕ) : Bool := (i < 18) || [19,22,23,30].contains i
def active64 (i : ℕ) : Bool := (i < 18) || [19,21,24,30].contains i
def active65 (i : ℕ) : Bool := (i < 18) || [19,22,24,30].contains i
def active66 (i : ℕ) : Bool := (i < 18) || [20,21,25,30].contains i
def active67 (i : ℕ) : Bool := (i < 18) || [20,22,25,30].contains i
def active68 (i : ℕ) : Bool := (i < 18) || [21,23,25,30].contains i
def active69 (i : ℕ) : Bool := (i < 18) || [22,23,25,30].contains i
def active70 (i : ℕ) : Bool := (i < 18) || [21,24,25,30].contains i
def active71 (i : ℕ) : Bool := (i < 18) || [22,24,25,30].contains i
def active (branch : Fin 72) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47, active48, active49, active50, active51, active52, active53, active54, active55, active56, active57, active58, active59, active60, active61, active62, active63, active64, active65, active66, active67, active68, active69, active70, active71] branch
def Satisfies (branch : Fin 72) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 38448
def mw1 : ℤ := -4280
def mw2 : ℤ := 2140
def mw3 : ℤ := 19192
def mw4 : ℤ := -2140
def mw5 : ℤ := 14272657698105440
def mw6 : ℤ := 1097044016904476
def mw7 : ℤ := 2343505963791332
def mw8 : ℤ := 168163628472
def mw9 : ℤ := -9586694720770650
def mw10 : ℤ := 12072134092822300
def mw11 : ℤ := 3550627674359500
def mw12 : ℤ := 177531383717975
def mw13 : ℤ := -355062767435950
def mw14 : ℤ := 1420251069743800
def mw15 : ℤ := 355062767435950
def mw16 : ℤ := 710125534871900
def mw17 : ℤ := 887656918589875
def mw18 : ℤ := 3568204954272374
def mw19 : ℤ := 274305794045174
def mw20 : ℤ := 586688137335380
def mw21 : ℤ := 87185334042
def mw22 : ℤ := -2396670580489482
def mw23 : ℤ := 3018029619875644
def mw24 : ℤ := 887655770551660
def mw25 : ℤ := 44382788527583
def mw26 : ℤ := -88765577055166
def mw27 : ℤ := 355062308220664
def mw28 : ℤ := 88765577055166
def mw29 : ℤ := 177531154110332
def mw30 : ℤ := 221913942637915
def mw31 : ℤ := 28545315213451240
def mw32 : ℤ := 2194088019765076
def mw33 : ℤ := 4687011897571924
def mw34 : ℤ := 336327256944
def mw35 : ℤ := -19173389318780778
def mw36 : ℤ := 24144268031057276
def mw37 : ℤ := 7101255303252140
def mw38 : ℤ := 355062765162607
def mw39 : ℤ := -710125530325214
def mw40 : ℤ := 2840502121300856
def mw41 : ℤ := 710125530325214
def mw42 : ℤ := 1420251060650428
def mw43 : ℤ := 1775313825813035
def mw44 : ℤ := 28545639451419352
def mw45 : ℤ := 2194446338317516
def mw46 : ℤ := 4693505068672300
def mw47 : ℤ := 697482672336
def mw48 : ℤ := -19173364521155334
def mw49 : ℤ := 24144236804417828
def mw50 : ℤ := 7101246118946420
def mw51 : ℤ := 355062305947321
def mw52 : ℤ := -710124611894642
def mw53 : ℤ := 2840498447578568
def mw54 : ℤ := 710124611894642
def mw55 : ℤ := 1420249223789284
def mw56 : ℤ := 1775311529736605
def wb0 : Weights := [(24,214)]
def wb0q : List (ℤ × Form) := [(214,AlphaNonzeroCrossRowTable.r24.form)]
theorem wb0_scan_active4 : scanOk active4 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active4 : valid rows active4 wb0 = true := (scan_valid_pairs rows active4 wb0 wb0q wb0_scan_active4).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows active4 wb0 wb0q wb0_scan_active4).2
theorem wb0_scan_active5 : scanOk active5 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active5 : valid rows active5 wb0 = true := (scan_valid_pairs rows active5 wb0 wb0q wb0_scan_active5).1
def wb1 : Weights := [(25,856)]
def wb1q : List (ℤ × Form) := [(856,AlphaNonzeroCrossRowTable.r25.form)]
theorem wb1_scan_active6 : scanOk active6 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active6 : valid rows active6 wb1 = true := (scan_valid_pairs rows active6 wb1 wb1q wb1_scan_active6).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active6 wb1 wb1q wb1_scan_active6).2
theorem wb1_scan_active7 : scanOk active7 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active7 : valid rows active7 wb1 = true := (scan_valid_pairs rows active7 wb1 wb1q wb1_scan_active7).1
theorem wb1_scan_active8 : scanOk active8 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active8 : valid rows active8 wb1 = true := (scan_valid_pairs rows active8 wb1 wb1q wb1_scan_active8).1
theorem wb1_scan_active9 : scanOk active9 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active9 : valid rows active9 wb1 = true := (scan_valid_pairs rows active9 wb1 wb1q wb1_scan_active9).1
def wb2 : Weights := [(24,214),(25,856)]
def wb2q : List (ℤ × Form) := [(214,AlphaNonzeroCrossRowTable.r24.form),(856,AlphaNonzeroCrossRowTable.r25.form)]
theorem wb2_scan_active10 : scanOk active10 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active10 : valid rows active10 wb2 = true := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).2
theorem wb2_scan_active11 : scanOk active11 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active11 : valid rows active11 wb2 = true := (scan_valid_pairs rows active11 wb2 wb2q wb2_scan_active11).1
def wb3 : Weights := [(26,10)]
def wb3q : List (ℤ × Form) := [(10,AlphaNonzeroCrossRowTable.r26.form)]
theorem wb3_scan_active12 : scanOk active12 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active12 : valid rows active12 wb3 = true := (scan_valid_pairs rows active12 wb3 wb3q wb3_scan_active12).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active12 wb3 wb3q wb3_scan_active12).2
theorem wb3_scan_active13 : scanOk active13 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active13 : valid rows active13 wb3 = true := (scan_valid_pairs rows active13 wb3 wb3q wb3_scan_active13).1
theorem wb3_scan_active14 : scanOk active14 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active14 : valid rows active14 wb3 = true := (scan_valid_pairs rows active14 wb3 wb3q wb3_scan_active14).1
theorem wb3_scan_active15 : scanOk active15 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active15 : valid rows active15 wb3 = true := (scan_valid_pairs rows active15 wb3 wb3q wb3_scan_active15).1
def wb4 : Weights := [(24,106),(26,10)]
def wb4q : List (ℤ × Form) := [(106,AlphaNonzeroCrossRowTable.r24.form),(10,AlphaNonzeroCrossRowTable.r26.form)]
theorem wb4_scan_active16 : scanOk active16 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active16 : valid rows active16 wb4 = true := (scan_valid_pairs rows active16 wb4 wb4q wb4_scan_active16).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows active16 wb4 wb4q wb4_scan_active16).2
theorem wb4_scan_active17 : scanOk active17 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active17 : valid rows active17 wb4 = true := (scan_valid_pairs rows active17 wb4 wb4q wb4_scan_active17).1
def wb5 : Weights := [(25,424),(26,10)]
def wb5q : List (ℤ × Form) := [(424,AlphaNonzeroCrossRowTable.r25.form),(10,AlphaNonzeroCrossRowTable.r26.form)]
theorem wb5_scan_active18 : scanOk active18 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active18 : valid rows active18 wb5 = true := (scan_valid_pairs rows active18 wb5 wb5q wb5_scan_active18).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active18 wb5 wb5q wb5_scan_active18).2
theorem wb5_scan_active19 : scanOk active19 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active19 : valid rows active19 wb5 = true := (scan_valid_pairs rows active19 wb5 wb5q wb5_scan_active19).1
theorem wb5_scan_active20 : scanOk active20 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active20 : valid rows active20 wb5 = true := (scan_valid_pairs rows active20 wb5 wb5q wb5_scan_active20).1
theorem wb5_scan_active21 : scanOk active21 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active21 : valid rows active21 wb5 = true := (scan_valid_pairs rows active21 wb5 wb5q wb5_scan_active21).1
def wb6 : Weights := [(24,106),(25,424),(26,10)]
def wb6q : List (ℤ × Form) := [(106,AlphaNonzeroCrossRowTable.r24.form),(424,AlphaNonzeroCrossRowTable.r25.form),(10,AlphaNonzeroCrossRowTable.r26.form)]
theorem wb6_scan_active22 : scanOk active22 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active22 : valid rows active22 wb6 = true := (scan_valid_pairs rows active22 wb6 wb6q wb6_scan_active22).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows active22 wb6 wb6q wb6_scan_active22).2
theorem wb6_scan_active23 : scanOk active23 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active23 : valid rows active23 wb6 = true := (scan_valid_pairs rows active23 wb6 wb6q wb6_scan_active23).1
def wb7 : Weights := [(27,54)]
def wb7q : List (ℤ × Form) := [(54,AlphaNonzeroCrossRowTable.r27.form)]
theorem wb7_scan_active24 : scanOk active24 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active24 : valid rows active24 wb7 = true := (scan_valid_pairs rows active24 wb7 wb7q wb7_scan_active24).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows active24 wb7 wb7q wb7_scan_active24).2
theorem wb7_scan_active25 : scanOk active25 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active25 : valid rows active25 wb7 = true := (scan_valid_pairs rows active25 wb7 wb7q wb7_scan_active25).1
theorem wb7_scan_active26 : scanOk active26 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active26 : valid rows active26 wb7 = true := (scan_valid_pairs rows active26 wb7 wb7q wb7_scan_active26).1
theorem wb7_scan_active27 : scanOk active27 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active27 : valid rows active27 wb7 = true := (scan_valid_pairs rows active27 wb7 wb7q wb7_scan_active27).1
def wb8 : Weights := [(24,mw15),(27,54)]
def wb8q : List (ℤ × Form) := [(mw15,AlphaNonzeroCrossRowTable.r24.form),(54,AlphaNonzeroCrossRowTable.r27.form)]
theorem wb8_scan_active28 : scanOk active28 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active28 : valid rows active28 wb8 = true := (scan_valid_pairs rows active28 wb8 wb8q wb8_scan_active28).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows active28 wb8 wb8q wb8_scan_active28).2
theorem wb8_scan_active29 : scanOk active29 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active29 : valid rows active29 wb8 = true := (scan_valid_pairs rows active29 wb8 wb8q wb8_scan_active29).1
def wb9 : Weights := [(25,mw14),(27,54)]
def wb9q : List (ℤ × Form) := [(mw14,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r27.form)]
theorem wb9_scan_active30 : scanOk active30 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active30 : valid rows active30 wb9 = true := (scan_valid_pairs rows active30 wb9 wb9q wb9_scan_active30).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows active30 wb9 wb9q wb9_scan_active30).2
theorem wb9_scan_active31 : scanOk active31 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active31 : valid rows active31 wb9 = true := (scan_valid_pairs rows active31 wb9 wb9q wb9_scan_active31).1
theorem wb9_scan_active32 : scanOk active32 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active32 : valid rows active32 wb9 = true := (scan_valid_pairs rows active32 wb9 wb9q wb9_scan_active32).1
theorem wb9_scan_active33 : scanOk active33 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active33 : valid rows active33 wb9 = true := (scan_valid_pairs rows active33 wb9 wb9q wb9_scan_active33).1
def wb10 : Weights := [(24,mw15),(25,mw14),(27,54)]
def wb10q : List (ℤ × Form) := [(mw15,AlphaNonzeroCrossRowTable.r24.form),(mw14,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r27.form)]
theorem wb10_scan_active34 : scanOk active34 rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_active34 : valid rows active34 wb10 = true := (scan_valid_pairs rows active34 wb10 wb10q wb10_scan_active34).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows active34 wb10 wb10q wb10_scan_active34).2
theorem wb10_scan_active35 : scanOk active35 rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_active35 : valid rows active35 wb10 = true := (scan_valid_pairs rows active35 wb10 wb10q wb10_scan_active35).1
def wb11 : Weights := [(28,54)]
def wb11q : List (ℤ × Form) := [(54,AlphaNonzeroCrossRowTable.r28.form)]
theorem wb11_scan_active36 : scanOk active36 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active36 : valid rows active36 wb11 = true := (scan_valid_pairs rows active36 wb11 wb11q wb11_scan_active36).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows active36 wb11 wb11q wb11_scan_active36).2
theorem wb11_scan_active37 : scanOk active37 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active37 : valid rows active37 wb11 = true := (scan_valid_pairs rows active37 wb11 wb11q wb11_scan_active37).1
theorem wb11_scan_active38 : scanOk active38 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active38 : valid rows active38 wb11 = true := (scan_valid_pairs rows active38 wb11 wb11q wb11_scan_active38).1
theorem wb11_scan_active39 : scanOk active39 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active39 : valid rows active39 wb11 = true := (scan_valid_pairs rows active39 wb11 wb11q wb11_scan_active39).1
def wb12 : Weights := [(24,mw28),(28,54)]
def wb12q : List (ℤ × Form) := [(mw28,AlphaNonzeroCrossRowTable.r24.form),(54,AlphaNonzeroCrossRowTable.r28.form)]
theorem wb12_scan_active40 : scanOk active40 rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_active40 : valid rows active40 wb12 = true := (scan_valid_pairs rows active40 wb12 wb12q wb12_scan_active40).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows active40 wb12 wb12q wb12_scan_active40).2
theorem wb12_scan_active41 : scanOk active41 rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_active41 : valid rows active41 wb12 = true := (scan_valid_pairs rows active41 wb12 wb12q wb12_scan_active41).1
def wb13 : Weights := [(25,mw27),(28,54)]
def wb13q : List (ℤ × Form) := [(mw27,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r28.form)]
theorem wb13_scan_active42 : scanOk active42 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active42 : valid rows active42 wb13 = true := (scan_valid_pairs rows active42 wb13 wb13q wb13_scan_active42).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows active42 wb13 wb13q wb13_scan_active42).2
theorem wb13_scan_active43 : scanOk active43 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active43 : valid rows active43 wb13 = true := (scan_valid_pairs rows active43 wb13 wb13q wb13_scan_active43).1
theorem wb13_scan_active44 : scanOk active44 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active44 : valid rows active44 wb13 = true := (scan_valid_pairs rows active44 wb13 wb13q wb13_scan_active44).1
theorem wb13_scan_active45 : scanOk active45 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active45 : valid rows active45 wb13 = true := (scan_valid_pairs rows active45 wb13 wb13q wb13_scan_active45).1
def wb14 : Weights := [(24,mw28),(25,mw27),(28,54)]
def wb14q : List (ℤ × Form) := [(mw28,AlphaNonzeroCrossRowTable.r24.form),(mw27,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r28.form)]
theorem wb14_scan_active46 : scanOk active46 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active46 : valid rows active46 wb14 = true := (scan_valid_pairs rows active46 wb14 wb14q wb14_scan_active46).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows active46 wb14 wb14q wb14_scan_active46).2
theorem wb14_scan_active47 : scanOk active47 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active47 : valid rows active47 wb14 = true := (scan_valid_pairs rows active47 wb14 wb14q wb14_scan_active47).1
def wb15 : Weights := [(29,54)]
def wb15q : List (ℤ × Form) := [(54,AlphaNonzeroCrossRowTable.r29.form)]
theorem wb15_scan_active48 : scanOk active48 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active48 : valid rows active48 wb15 = true := (scan_valid_pairs rows active48 wb15 wb15q wb15_scan_active48).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows active48 wb15 wb15q wb15_scan_active48).2
theorem wb15_scan_active49 : scanOk active49 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active49 : valid rows active49 wb15 = true := (scan_valid_pairs rows active49 wb15 wb15q wb15_scan_active49).1
theorem wb15_scan_active50 : scanOk active50 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active50 : valid rows active50 wb15 = true := (scan_valid_pairs rows active50 wb15 wb15q wb15_scan_active50).1
theorem wb15_scan_active51 : scanOk active51 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active51 : valid rows active51 wb15 = true := (scan_valid_pairs rows active51 wb15 wb15q wb15_scan_active51).1
def wb16 : Weights := [(24,mw41),(29,54)]
def wb16q : List (ℤ × Form) := [(mw41,AlphaNonzeroCrossRowTable.r24.form),(54,AlphaNonzeroCrossRowTable.r29.form)]
theorem wb16_scan_active52 : scanOk active52 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active52 : valid rows active52 wb16 = true := (scan_valid_pairs rows active52 wb16 wb16q wb16_scan_active52).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows active52 wb16 wb16q wb16_scan_active52).2
theorem wb16_scan_active53 : scanOk active53 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active53 : valid rows active53 wb16 = true := (scan_valid_pairs rows active53 wb16 wb16q wb16_scan_active53).1
def wb17 : Weights := [(25,mw40),(29,54)]
def wb17q : List (ℤ × Form) := [(mw40,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r29.form)]
theorem wb17_scan_active54 : scanOk active54 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active54 : valid rows active54 wb17 = true := (scan_valid_pairs rows active54 wb17 wb17q wb17_scan_active54).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows active54 wb17 wb17q wb17_scan_active54).2
theorem wb17_scan_active55 : scanOk active55 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active55 : valid rows active55 wb17 = true := (scan_valid_pairs rows active55 wb17 wb17q wb17_scan_active55).1
theorem wb17_scan_active56 : scanOk active56 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active56 : valid rows active56 wb17 = true := (scan_valid_pairs rows active56 wb17 wb17q wb17_scan_active56).1
theorem wb17_scan_active57 : scanOk active57 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active57 : valid rows active57 wb17 = true := (scan_valid_pairs rows active57 wb17 wb17q wb17_scan_active57).1
def wb18 : Weights := [(24,mw41),(25,mw40),(29,54)]
def wb18q : List (ℤ × Form) := [(mw41,AlphaNonzeroCrossRowTable.r24.form),(mw40,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r29.form)]
theorem wb18_scan_active58 : scanOk active58 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active58 : valid rows active58 wb18 = true := (scan_valid_pairs rows active58 wb18 wb18q wb18_scan_active58).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows active58 wb18 wb18q wb18_scan_active58).2
theorem wb18_scan_active59 : scanOk active59 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active59 : valid rows active59 wb18 = true := (scan_valid_pairs rows active59 wb18 wb18q wb18_scan_active59).1
def wb19 : Weights := [(30,54)]
def wb19q : List (ℤ × Form) := [(54,AlphaNonzeroCrossRowTable.r30.form)]
theorem wb19_scan_active60 : scanOk active60 rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_active60 : valid rows active60 wb19 = true := (scan_valid_pairs rows active60 wb19 wb19q wb19_scan_active60).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows active60 wb19 wb19q wb19_scan_active60).2
theorem wb19_scan_active61 : scanOk active61 rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_active61 : valid rows active61 wb19 = true := (scan_valid_pairs rows active61 wb19 wb19q wb19_scan_active61).1
theorem wb19_scan_active62 : scanOk active62 rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_active62 : valid rows active62 wb19 = true := (scan_valid_pairs rows active62 wb19 wb19q wb19_scan_active62).1
theorem wb19_scan_active63 : scanOk active63 rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_active63 : valid rows active63 wb19 = true := (scan_valid_pairs rows active63 wb19 wb19q wb19_scan_active63).1
def wb20 : Weights := [(24,mw54),(30,54)]
def wb20q : List (ℤ × Form) := [(mw54,AlphaNonzeroCrossRowTable.r24.form),(54,AlphaNonzeroCrossRowTable.r30.form)]
theorem wb20_scan_active64 : scanOk active64 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active64 : valid rows active64 wb20 = true := (scan_valid_pairs rows active64 wb20 wb20q wb20_scan_active64).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows active64 wb20 wb20q wb20_scan_active64).2
theorem wb20_scan_active65 : scanOk active65 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active65 : valid rows active65 wb20 = true := (scan_valid_pairs rows active65 wb20 wb20q wb20_scan_active65).1
def wb21 : Weights := [(25,mw53),(30,54)]
def wb21q : List (ℤ × Form) := [(mw53,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r30.form)]
theorem wb21_scan_active66 : scanOk active66 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active66 : valid rows active66 wb21 = true := (scan_valid_pairs rows active66 wb21 wb21q wb21_scan_active66).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows active66 wb21 wb21q wb21_scan_active66).2
theorem wb21_scan_active67 : scanOk active67 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active67 : valid rows active67 wb21 = true := (scan_valid_pairs rows active67 wb21 wb21q wb21_scan_active67).1
theorem wb21_scan_active68 : scanOk active68 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active68 : valid rows active68 wb21 = true := (scan_valid_pairs rows active68 wb21 wb21q wb21_scan_active68).1
theorem wb21_scan_active69 : scanOk active69 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active69 : valid rows active69 wb21 = true := (scan_valid_pairs rows active69 wb21 wb21q wb21_scan_active69).1
def wb22 : Weights := [(24,mw54),(25,mw53),(30,54)]
def wb22q : List (ℤ × Form) := [(mw54,AlphaNonzeroCrossRowTable.r24.form),(mw53,AlphaNonzeroCrossRowTable.r25.form),(54,AlphaNonzeroCrossRowTable.r30.form)]
theorem wb22_scan_active70 : scanOk active70 rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_active70 : valid rows active70 wb22 = true := (scan_valid_pairs rows active70 wb22 wb22q wb22_scan_active70).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows active70 wb22 wb22q wb22_scan_active70).2
theorem wb22_scan_active71 : scanOk active71 rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_active71 : valid rows active71 wb22 = true := (scan_valid_pairs rows active71 wb22 wb22q wb22_scan_active71).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(10,2247),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(2247,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,107),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(20,214),(21,214)]
private def b1wq : List (ℤ × Form) := [(107,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(214,AlphaNonzeroCrossRowTable.r20.form),(214,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,214),(10,2247),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r9.form),(2247,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(20,214),(22,107)]
private def b1wq : List (ℤ × Form) := [(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(214,AlphaNonzeroCrossRowTable.r20.form),(107,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(8,214),(10,1391),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r8.form),(1391,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(12,107),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(21,214),(23,856)]
private def b1wq : List (ℤ × Form) := [(107,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(214,AlphaNonzeroCrossRowTable.r21.form),(856,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(8,214),(9,214),(10,1391),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r8.form),(214,AlphaNonzeroCrossRowTable.r9.form),(1391,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active3 : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3 : valid rows active3 b0w = true := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).2
private def b1w : Weights := [(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(22,107),(23,856)]
private def b1wq : List (ℤ × Form) := [(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(107,AlphaNonzeroCrossRowTable.r22.form),(856,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active3 : scanOk active3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3 : valid rows active3 b1w = true := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3, b1w_valid_active3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,214),(10,1819),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r9.form),(1819,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active4 : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4 : valid rows active4 b0w = true := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).2
private def b1w : Weights := [(12,107),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(21,214)]
private def b1wq : List (ℤ × Form) := [(107,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(214,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active4 : scanOk active4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4 : valid rows active4 b1w = true := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4, b1w_valid_active4, wb0_valid_active4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,428),(10,1819),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(428,AlphaNonzeroCrossRowTable.r9.form),(1819,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active5 : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5 : valid rows active5 b0w = true := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).2
private def b1w : Weights := [(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(19,856),(22,107)]
private def b1wq : List (ℤ × Form) := [(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(856,AlphaNonzeroCrossRowTable.r19.form),(107,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active5 : scanOk active5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5 : valid rows active5 b1w = true := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    6059280933 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5, b1w_valid_active5, wb0_valid_active5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(10,963),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(963,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active6 : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6 : valid rows active6 b0w = true := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).2
private def b1w : Weights := [(12,535),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(20,214),(21,214)]
private def b1wq : List (ℤ × Form) := [(535,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(214,AlphaNonzeroCrossRowTable.r20.form),(214,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active6 : scanOk active6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6 : valid rows active6 b1w = true := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6, b1w_valid_active6, wb1_valid_active6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,214),(10,963),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r9.form),(963,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active7 : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active7 : valid rows active7 b0w = true := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).2
private def b1w : Weights := [(12,428),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(20,214),(22,107)]
private def b1wq : List (ℤ × Form) := [(428,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(214,AlphaNonzeroCrossRowTable.r20.form),(107,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active7 : scanOk active7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active7 : valid rows active7 b1w = true := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active7, b1w_valid_active7, wb1_valid_active7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(8,214),(10,107),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r8.form),(107,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,535),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(21,214),(23,856)]
private def b1wq : List (ℤ × Form) := [(535,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(214,AlphaNonzeroCrossRowTable.r21.form),(856,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, wb1_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(8,214),(9,214),(10,107),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r8.form),(214,AlphaNonzeroCrossRowTable.r9.form),(107,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active9 : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active9 : valid rows active9 b0w = true := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).2
private def b1w : Weights := [(12,428),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(22,107),(23,856)]
private def b1wq : List (ℤ × Form) := [(428,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(107,AlphaNonzeroCrossRowTable.r22.form),(856,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active9 : scanOk active9 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active9 : valid rows active9 b1w = true := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active9, b1w_valid_active9, wb1_valid_active9⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,214),(10,535),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(214,AlphaNonzeroCrossRowTable.r9.form),(535,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,535),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(21,214)]
private def b1wq : List (ℤ × Form) := [(535,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(214,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, wb2_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,mw0),(4,4280),(6,mw1),(7,5778),(9,428),(10,535),(11,mw2)]
private def b0wq : List (ℤ × Form) := [(mw0,AlphaNonzeroCrossRowTable.r2.form),(4280,AlphaNonzeroCrossRowTable.r4.form),(mw1,AlphaNonzeroCrossRowTable.r6.form),(5778,AlphaNonzeroCrossRowTable.r7.form),(428,AlphaNonzeroCrossRowTable.r9.form),(535,AlphaNonzeroCrossRowTable.r10.form),(mw2,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(12,428),(13,-214),(14,856),(15,214),(16,214),(17,428),(18,20),(22,107)]
private def b1wq : List (ℤ × Form) := [(428,AlphaNonzeroCrossRowTable.r12.form),(-214,AlphaNonzeroCrossRowTable.r13.form),(856,AlphaNonzeroCrossRowTable.r14.form),(214,AlphaNonzeroCrossRowTable.r15.form),(214,AlphaNonzeroCrossRowTable.r16.form),(428,AlphaNonzeroCrossRowTable.r17.form),(20,AlphaNonzeroCrossRowTable.r18.form),(107,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    6059280505 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11, wb2_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(10,1113),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(1113,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active12 : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active12 : valid rows active12 b0w = true := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).2
private def b1w : Weights := [(12,53),(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(20,106),(21,106)]
private def b1wq : List (ℤ × Form) := [(53,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(106,AlphaNonzeroCrossRowTable.r20.form),(106,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active12 : scanOk active12 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active12 : valid rows active12 b1w = true := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (b0w ++ (b1w ++ (wb3)))
    (b0wq ++ (b1wq ++ (wb3q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active12, b1w_valid_active12, wb3_valid_active12⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb3q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,106),(10,1113),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r9.form),(1113,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active13 : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active13 : valid rows active13 b0w = true := (scan_valid_pairs rows active13 b0w b0wq b0w_scan_active13).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active13 b0w b0wq b0w_scan_active13).2
private def b1w : Weights := [(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(20,106),(22,53)]
private def b1wq : List (ℤ × Form) := [(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(106,AlphaNonzeroCrossRowTable.r20.form),(53,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active13 : scanOk active13 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active13 : valid rows active13 b1w = true := (scan_valid_pairs rows active13 b1w b1wq b1w_scan_active13).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active13 b1w b1wq b1w_scan_active13).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (b0w ++ (b1w ++ (wb3)))
    (b0wq ++ (b1wq ++ (wb3q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active13, b1w_valid_active13, wb3_valid_active13⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb3q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(8,106),(10,689),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r8.form),(689,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active14 : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active14 : valid rows active14 b0w = true := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).2
private def b1w : Weights := [(12,53),(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(21,106),(23,424)]
private def b1wq : List (ℤ × Form) := [(53,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(106,AlphaNonzeroCrossRowTable.r21.form),(424,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active14 : scanOk active14 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active14 : valid rows active14 b1w = true := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (b0w ++ (b1w ++ (wb3)))
    (b0wq ++ (b1wq ++ (wb3q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active14, b1w_valid_active14, wb3_valid_active14⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb3q_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(8,106),(9,106),(10,689),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r8.form),(106,AlphaNonzeroCrossRowTable.r9.form),(689,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active15 : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active15 : valid rows active15 b0w = true := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).2
private def b1w : Weights := [(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(22,53),(23,424)]
private def b1wq : List (ℤ × Form) := [(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(53,AlphaNonzeroCrossRowTable.r22.form),(424,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active15 : scanOk active15 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active15 : valid rows active15 b1w = true := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (b0w ++ (b1w ++ (wb3)))
    (b0wq ++ (b1wq ++ (wb3q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active15, b1w_valid_active15, wb3_valid_active15⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb3q_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,106),(10,901),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r9.form),(901,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active16 : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active16 : valid rows active16 b0w = true := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).2
private def b1w : Weights := [(12,53),(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(21,106)]
private def b1wq : List (ℤ × Form) := [(53,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(106,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active16 : scanOk active16 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active16 : valid rows active16 b1w = true := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (b0w ++ (b1w ++ (wb4)))
    (b0wq ++ (b1wq ++ (wb4q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active16, b1w_valid_active16, wb4_valid_active16⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb4q_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,212),(10,901),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(212,AlphaNonzeroCrossRowTable.r9.form),(901,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active17 : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active17 : valid rows active17 b0w = true := (scan_valid_pairs rows active17 b0w b0wq b0w_scan_active17).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active17 b0w b0wq b0w_scan_active17).2
private def b1w : Weights := [(13,-106),(14,424),(15,106),(16,106),(17,212),(19,424),(22,53)]
private def b1wq : List (ℤ × Form) := [(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(424,AlphaNonzeroCrossRowTable.r19.form),(53,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active17 : scanOk active17 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active17 : valid rows active17 b1w = true := (scan_valid_pairs rows active17 b1w b1wq b1w_scan_active17).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active17 b1w b1wq b1w_scan_active17).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (b0w ++ (b1w ++ (wb4)))
    (b0wq ++ (b1wq ++ (wb4q)))
    3029674527 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active17, b1w_valid_active17, wb4_valid_active17⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb4q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(10,477),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(477,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active18 : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active18 : valid rows active18 b0w = true := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).2
private def b1w : Weights := [(12,265),(13,-106),(14,424),(15,106),(16,106),(17,212),(20,106),(21,106)]
private def b1wq : List (ℤ × Form) := [(265,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(106,AlphaNonzeroCrossRowTable.r20.form),(106,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active18 : scanOk active18 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active18 : valid rows active18 b1w = true := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (b0w ++ (b1w ++ (wb5)))
    (b0wq ++ (b1wq ++ (wb5q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active18, b1w_valid_active18, wb5_valid_active18⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb5q_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,106),(10,477),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r9.form),(477,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active19 : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active19 : valid rows active19 b0w = true := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).2
private def b1w : Weights := [(12,212),(13,-106),(14,424),(15,106),(16,106),(17,212),(20,106),(22,53)]
private def b1wq : List (ℤ × Form) := [(212,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(106,AlphaNonzeroCrossRowTable.r20.form),(53,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active19 : scanOk active19 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active19 : valid rows active19 b1w = true := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (b0w ++ (b1w ++ (wb5)))
    (b0wq ++ (b1wq ++ (wb5q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active19, b1w_valid_active19, wb5_valid_active19⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb5q_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(8,106),(10,53),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r8.form),(53,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active20 : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active20 : valid rows active20 b0w = true := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).2
private def b1w : Weights := [(12,265),(13,-106),(14,424),(15,106),(16,106),(17,212),(21,106),(23,424)]
private def b1wq : List (ℤ × Form) := [(265,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(106,AlphaNonzeroCrossRowTable.r21.form),(424,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active20 : scanOk active20 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active20 : valid rows active20 b1w = true := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (b0w ++ (b1w ++ (wb5)))
    (b0wq ++ (b1wq ++ (wb5q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active20, b1w_valid_active20, wb5_valid_active20⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb5q_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(8,106),(9,106),(10,53),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r8.form),(106,AlphaNonzeroCrossRowTable.r9.form),(53,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active21 : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active21 : valid rows active21 b0w = true := (scan_valid_pairs rows active21 b0w b0wq b0w_scan_active21).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active21 b0w b0wq b0w_scan_active21).2
private def b1w : Weights := [(12,212),(13,-106),(14,424),(15,106),(16,106),(17,212),(22,53),(23,424)]
private def b1wq : List (ℤ × Form) := [(212,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(53,AlphaNonzeroCrossRowTable.r22.form),(424,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active21 : scanOk active21 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active21 : valid rows active21 b1w = true := (scan_valid_pairs rows active21 b1w b1wq b1w_scan_active21).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active21 b1w b1wq b1w_scan_active21).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (b0w ++ (b1w ++ (wb5)))
    (b0wq ++ (b1wq ++ (wb5q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active21, b1w_valid_active21, wb5_valid_active21⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb5q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,106),(10,265),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(106,AlphaNonzeroCrossRowTable.r9.form),(265,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(12,265),(13,-106),(14,424),(15,106),(16,106),(17,212),(21,106)]
private def b1wq : List (ℤ × Form) := [(265,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(106,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w ++ (wb6)))
    (b0wq ++ (b1wq ++ (wb6q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22, wb6_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb6q_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(2,mw3),(4,mw2),(5,10),(6,mw4),(7,2872),(9,212),(10,265),(11,1060)]
private def b0wq : List (ℤ × Form) := [(mw3,AlphaNonzeroCrossRowTable.r2.form),(mw2,AlphaNonzeroCrossRowTable.r4.form),(10,AlphaNonzeroCrossRowTable.r5.form),(mw4,AlphaNonzeroCrossRowTable.r6.form),(2872,AlphaNonzeroCrossRowTable.r7.form),(212,AlphaNonzeroCrossRowTable.r9.form),(265,AlphaNonzeroCrossRowTable.r10.form),(1060,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active23 : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active23 : valid rows active23 b0w = true := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).2
private def b1w : Weights := [(12,212),(13,-106),(14,424),(15,106),(16,106),(17,212),(22,53)]
private def b1wq : List (ℤ × Form) := [(212,AlphaNonzeroCrossRowTable.r12.form),(-106,AlphaNonzeroCrossRowTable.r13.form),(424,AlphaNonzeroCrossRowTable.r14.form),(106,AlphaNonzeroCrossRowTable.r15.form),(106,AlphaNonzeroCrossRowTable.r16.form),(212,AlphaNonzeroCrossRowTable.r17.form),(53,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active23 : scanOk active23 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active23 : valid rows active23 b1w = true := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (b0w ++ (b1w ++ (wb6)))
    (b0wq ++ (b1wq ++ (wb6q)))
    3029674315 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active23, b1w_valid_active23, wb6_valid_active23⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb6q_eq])
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(10,3728159058077475),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(3728159058077475,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active24 : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active24 : valid rows active24 b0w = true := (scan_valid_pairs rows active24 b0w b0wq b0w_scan_active24).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active24 b0w b0wq b0w_scan_active24).2
private def b1w : Weights := [(12,mw12),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(20,mw15),(21,mw15)]
private def b1wq : List (ℤ × Form) := [(mw12,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw15,AlphaNonzeroCrossRowTable.r20.form),(mw15,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active24 : scanOk active24 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active24 : valid rows active24 b1w = true := (scan_valid_pairs rows active24 b1w b1wq b1w_scan_active24).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active24 b1w b1wq b1w_scan_active24).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 (b0w ++ (b1w ++ (wb7)))
    (b0wq ++ (b1wq ++ (wb7q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active24, b1w_valid_active24, wb7_valid_active24⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb7q_eq])
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw15),(10,3728159058077475),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(3728159058077475,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active25 : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active25 : valid rows active25 b0w = true := (scan_valid_pairs rows active25 b0w b0wq b0w_scan_active25).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active25 b0w b0wq b0w_scan_active25).2
private def b1w : Weights := [(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(20,mw15),(22,mw12)]
private def b1wq : List (ℤ × Form) := [(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw15,AlphaNonzeroCrossRowTable.r20.form),(mw12,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active25 : scanOk active25 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active25 : valid rows active25 b1w = true := (scan_valid_pairs rows active25 b1w b1wq b1w_scan_active25).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active25 b1w b1wq b1w_scan_active25).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 (b0w ++ (b1w ++ (wb7)))
    (b0wq ++ (b1wq ++ (wb7q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active25, b1w_valid_active25, wb7_valid_active25⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb7q_eq])
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(8,mw15),(10,2307907988333675),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r8.form),(2307907988333675,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active26 : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active26 : valid rows active26 b0w = true := (scan_valid_pairs rows active26 b0w b0wq b0w_scan_active26).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active26 b0w b0wq b0w_scan_active26).2
private def b1w : Weights := [(12,mw12),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(21,mw15),(23,mw14)]
private def b1wq : List (ℤ × Form) := [(mw12,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw15,AlphaNonzeroCrossRowTable.r21.form),(mw14,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active26 : scanOk active26 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active26 : valid rows active26 b1w = true := (scan_valid_pairs rows active26 b1w b1wq b1w_scan_active26).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active26 b1w b1wq b1w_scan_active26).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 (b0w ++ (b1w ++ (wb7)))
    (b0wq ++ (b1wq ++ (wb7q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active26, b1w_valid_active26, wb7_valid_active26⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb7q_eq])
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(8,mw15),(9,mw15),(10,2307907988333675),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r8.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(2307907988333675,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active27 : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active27 : valid rows active27 b0w = true := (scan_valid_pairs rows active27 b0w b0wq b0w_scan_active27).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active27 b0w b0wq b0w_scan_active27).2
private def b1w : Weights := [(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(22,mw12),(23,mw14)]
private def b1wq : List (ℤ × Form) := [(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw12,AlphaNonzeroCrossRowTable.r22.form),(mw14,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active27 : scanOk active27 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active27 : valid rows active27 b1w = true := (scan_valid_pairs rows active27 b1w b1wq b1w_scan_active27).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active27 b1w b1wq b1w_scan_active27).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 (b0w ++ (b1w ++ (wb7)))
    (b0wq ++ (b1wq ++ (wb7q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active27, b1w_valid_active27, wb7_valid_active27⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb7q_eq])
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw15),(10,3018033523205575),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(3018033523205575,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active28 : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active28 : valid rows active28 b0w = true := (scan_valid_pairs rows active28 b0w b0wq b0w_scan_active28).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active28 b0w b0wq b0w_scan_active28).2
private def b1w : Weights := [(12,mw12),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(21,mw15)]
private def b1wq : List (ℤ × Form) := [(mw12,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw15,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active28 : scanOk active28 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active28 : valid rows active28 b1w = true := (scan_valid_pairs rows active28 b1w b1wq b1w_scan_active28).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active28 b1w b1wq b1w_scan_active28).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 (b0w ++ (b1w ++ (wb8)))
    (b0wq ++ (b1wq ++ (wb8q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active28, b1w_valid_active28, wb8_valid_active28⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb8q_eq])
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw16),(10,3018033523205575),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw16,AlphaNonzeroCrossRowTable.r9.form),(3018033523205575,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active29 : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active29 : valid rows active29 b0w = true := (scan_valid_pairs rows active29 b0w b0wq b0w_scan_active29).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active29 b0w b0wq b0w_scan_active29).2
private def b1w : Weights := [(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(19,mw14),(22,mw12)]
private def b1wq : List (ℤ × Form) := [(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw14,AlphaNonzeroCrossRowTable.r19.form),(mw12,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active29 : scanOk active29 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active29 : valid rows active29 b1w = true := (scan_valid_pairs rows active29 b1w b1wq b1w_scan_active29).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active29 b1w b1wq b1w_scan_active29).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 (b0w ++ (b1w ++ (wb8)))
    (b0wq ++ (b1wq ++ (wb8q)))
    21234620344924592649 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active29, b1w_valid_active29, wb8_valid_active29⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb8q_eq])
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(10,1597782453461775),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(1597782453461775,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active30 : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active30 : valid rows active30 b0w = true := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).2
private def b1w : Weights := [(12,mw17),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(20,mw15),(21,mw15)]
private def b1wq : List (ℤ × Form) := [(mw17,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw15,AlphaNonzeroCrossRowTable.r20.form),(mw15,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active30 : scanOk active30 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active30 : valid rows active30 b1w = true := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 (b0w ++ (b1w ++ (wb9)))
    (b0wq ++ (b1wq ++ (wb9q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active30, b1w_valid_active30, wb9_valid_active30⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb9q_eq])
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw15),(10,1597782453461775),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(1597782453461775,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active31 : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active31 : valid rows active31 b0w = true := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).2
private def b1w : Weights := [(12,mw16),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(20,mw15),(22,mw12)]
private def b1wq : List (ℤ × Form) := [(mw16,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw15,AlphaNonzeroCrossRowTable.r20.form),(mw12,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active31 : scanOk active31 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active31 : valid rows active31 b1w = true := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 (b0w ++ (b1w ++ (wb9)))
    (b0wq ++ (b1wq ++ (wb9q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active31, b1w_valid_active31, wb9_valid_active31⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb9q_eq])
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(8,mw15),(10,mw12),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r8.form),(mw12,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active32 : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active32 : valid rows active32 b0w = true := (scan_valid_pairs rows active32 b0w b0wq b0w_scan_active32).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active32 b0w b0wq b0w_scan_active32).2
private def b1w : Weights := [(12,mw17),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(21,mw15),(23,mw14)]
private def b1wq : List (ℤ × Form) := [(mw17,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw15,AlphaNonzeroCrossRowTable.r21.form),(mw14,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active32 : scanOk active32 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active32 : valid rows active32 b1w = true := (scan_valid_pairs rows active32 b1w b1wq b1w_scan_active32).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active32 b1w b1wq b1w_scan_active32).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 (b0w ++ (b1w ++ (wb9)))
    (b0wq ++ (b1wq ++ (wb9q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active32, b1w_valid_active32, wb9_valid_active32⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb9q_eq])
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(8,mw15),(9,mw15),(10,mw12),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r8.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(mw12,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active33 : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active33 : valid rows active33 b0w = true := (scan_valid_pairs rows active33 b0w b0wq b0w_scan_active33).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active33 b0w b0wq b0w_scan_active33).2
private def b1w : Weights := [(12,mw16),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(22,mw12),(23,mw14)]
private def b1wq : List (ℤ × Form) := [(mw16,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw12,AlphaNonzeroCrossRowTable.r22.form),(mw14,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active33 : scanOk active33 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active33 : valid rows active33 b1w = true := (scan_valid_pairs rows active33 b1w b1wq b1w_scan_active33).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active33 b1w b1wq b1w_scan_active33).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 (b0w ++ (b1w ++ (wb9)))
    (b0wq ++ (b1wq ++ (wb9q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active33, b1w_valid_active33, wb9_valid_active33⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb9q_eq])
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw15),(10,mw17),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw15,AlphaNonzeroCrossRowTable.r9.form),(mw17,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active34 : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active34 : valid rows active34 b0w = true := (scan_valid_pairs rows active34 b0w b0wq b0w_scan_active34).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active34 b0w b0wq b0w_scan_active34).2
private def b1w : Weights := [(12,mw17),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(21,mw15)]
private def b1wq : List (ℤ × Form) := [(mw17,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw15,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active34 : scanOk active34 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active34 : valid rows active34 b1w = true := (scan_valid_pairs rows active34 b1w b1wq b1w_scan_active34).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active34 b1w b1wq b1w_scan_active34).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 (b0w ++ (b1w ++ (wb10)))
    (b0wq ++ (b1wq ++ (wb10q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active34, b1w_valid_active34, wb10_valid_active34⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb10q_eq])
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,mw5),(1,mw6),(2,mw7),(3,mw8),(5,mw9),(6,mw10),(9,mw16),(10,mw17),(11,mw11)]
private def b0wq : List (ℤ × Form) := [(mw5,AlphaNonzeroCrossRowTable.r0.form),(mw6,AlphaNonzeroCrossRowTable.r1.form),(mw7,AlphaNonzeroCrossRowTable.r2.form),(mw8,AlphaNonzeroCrossRowTable.r3.form),(mw9,AlphaNonzeroCrossRowTable.r5.form),(mw10,AlphaNonzeroCrossRowTable.r6.form),(mw16,AlphaNonzeroCrossRowTable.r9.form),(mw17,AlphaNonzeroCrossRowTable.r10.form),(mw11,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active35 : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active35 : valid rows active35 b0w = true := (scan_valid_pairs rows active35 b0w b0wq b0w_scan_active35).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active35 b0w b0wq b0w_scan_active35).2
private def b1w : Weights := [(12,mw16),(13,mw13),(14,mw14),(15,mw15),(16,mw15),(17,mw16),(22,mw12)]
private def b1wq : List (ℤ × Form) := [(mw16,AlphaNonzeroCrossRowTable.r12.form),(mw13,AlphaNonzeroCrossRowTable.r13.form),(mw14,AlphaNonzeroCrossRowTable.r14.form),(mw15,AlphaNonzeroCrossRowTable.r15.form),(mw15,AlphaNonzeroCrossRowTable.r16.form),(mw16,AlphaNonzeroCrossRowTable.r17.form),(mw12,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active35 : scanOk active35 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active35 : valid rows active35 b1w = true := (scan_valid_pairs rows active35 b1w b1wq b1w_scan_active35).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active35 b1w b1wq b1w_scan_active35).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 (b0w ++ (b1w ++ (wb10)))
    (b0wq ++ (b1wq ++ (wb10q)))
    21233910219389720749 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active35, b1w_valid_active35, wb10_valid_active35⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb10q_eq])
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(10,932038559079243),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(932038559079243,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active36 : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active36 : valid rows active36 b0w = true := (scan_valid_pairs rows active36 b0w b0wq b0w_scan_active36).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active36 b0w b0wq b0w_scan_active36).2
private def b1w : Weights := [(12,mw25),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(20,mw28),(21,mw28)]
private def b1wq : List (ℤ × Form) := [(mw25,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw28,AlphaNonzeroCrossRowTable.r20.form),(mw28,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active36 : scanOk active36 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active36 : valid rows active36 b1w = true := (scan_valid_pairs rows active36 b1w b1wq b1w_scan_active36).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active36 b1w b1wq b1w_scan_active36).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 (b0w ++ (b1w ++ (wb11)))
    (b0wq ++ (b1wq ++ (wb11q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active36, b1w_valid_active36, wb11_valid_active36⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb11q_eq])
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw28),(10,932038559079243),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(932038559079243,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active37 : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active37 : valid rows active37 b0w = true := (scan_valid_pairs rows active37 b0w b0wq b0w_scan_active37).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active37 b0w b0wq b0w_scan_active37).2
private def b1w : Weights := [(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(20,mw28),(22,mw25)]
private def b1wq : List (ℤ × Form) := [(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw28,AlphaNonzeroCrossRowTable.r20.form),(mw25,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active37 : scanOk active37 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active37 : valid rows active37 b1w = true := (scan_valid_pairs rows active37 b1w b1wq b1w_scan_active37).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active37 b1w b1wq b1w_scan_active37).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 (b0w ++ (b1w ++ (wb11)))
    (b0wq ++ (b1wq ++ (wb11q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active37, b1w_valid_active37, wb11_valid_active37⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb11q_eq])
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(8,mw28),(10,576976250858579),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r8.form),(576976250858579,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active38 : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active38 : valid rows active38 b0w = true := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).2
private def b1w : Weights := [(12,mw25),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(21,mw28),(23,mw27)]
private def b1wq : List (ℤ × Form) := [(mw25,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw28,AlphaNonzeroCrossRowTable.r21.form),(mw27,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active38 : scanOk active38 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active38 : valid rows active38 b1w = true := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 (b0w ++ (b1w ++ (wb11)))
    (b0wq ++ (b1wq ++ (wb11q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active38, b1w_valid_active38, wb11_valid_active38⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb11q_eq])
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(8,mw28),(9,mw28),(10,576976250858579),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r8.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(576976250858579,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active39 : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active39 : valid rows active39 b0w = true := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).2
private def b1w : Weights := [(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(22,mw25),(23,mw27)]
private def b1wq : List (ℤ × Form) := [(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw25,AlphaNonzeroCrossRowTable.r22.form),(mw27,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active39 : scanOk active39 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active39 : valid rows active39 b1w = true := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 (b0w ++ (b1w ++ (wb11)))
    (b0wq ++ (b1wq ++ (wb11q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active39, b1w_valid_active39, wb11_valid_active39⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb11q_eq])
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw28),(10,754507404968911),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(754507404968911,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active40 : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active40 : valid rows active40 b0w = true := (scan_valid_pairs rows active40 b0w b0wq b0w_scan_active40).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active40 b0w b0wq b0w_scan_active40).2
private def b1w : Weights := [(12,mw25),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(21,mw28)]
private def b1wq : List (ℤ × Form) := [(mw25,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw28,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active40 : scanOk active40 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active40 : valid rows active40 b1w = true := (scan_valid_pairs rows active40 b1w b1wq b1w_scan_active40).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active40 b1w b1wq b1w_scan_active40).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 (b0w ++ (b1w ++ (wb12)))
    (b0wq ++ (b1wq ++ (wb12q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active40, b1w_valid_active40, wb12_valid_active40⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb12q_eq])
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw29),(10,754507404968911),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw29,AlphaNonzeroCrossRowTable.r9.form),(754507404968911,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active41 : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active41 : valid rows active41 b0w = true := (scan_valid_pairs rows active41 b0w b0wq b0w_scan_active41).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active41 b0w b0wq b0w_scan_active41).2
private def b1w : Weights := [(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(19,mw27),(22,mw25)]
private def b1wq : List (ℤ × Form) := [(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw27,AlphaNonzeroCrossRowTable.r19.form),(mw25,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active41 : scanOk active41 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active41 : valid rows active41 b1w = true := (scan_valid_pairs rows active41 b1w b1wq b1w_scan_active41).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active41 b1w b1wq b1w_scan_active41).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 (b0w ++ (b1w ++ (wb12)))
    (b0wq ++ (b1wq ++ (wb12q)))
    5430127512885751269 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active41, b1w_valid_active41, wb12_valid_active41⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb12q_eq])
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(10,399445096748247),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(399445096748247,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active42 : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active42 : valid rows active42 b0w = true := (scan_valid_pairs rows active42 b0w b0wq b0w_scan_active42).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active42 b0w b0wq b0w_scan_active42).2
private def b1w : Weights := [(12,mw30),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(20,mw28),(21,mw28)]
private def b1wq : List (ℤ × Form) := [(mw30,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw28,AlphaNonzeroCrossRowTable.r20.form),(mw28,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active42 : scanOk active42 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active42 : valid rows active42 b1w = true := (scan_valid_pairs rows active42 b1w b1wq b1w_scan_active42).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active42 b1w b1wq b1w_scan_active42).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 (b0w ++ (b1w ++ (wb13)))
    (b0wq ++ (b1wq ++ (wb13q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active42, b1w_valid_active42, wb13_valid_active42⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb13q_eq])
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw28),(10,399445096748247),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(399445096748247,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active43 : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active43 : valid rows active43 b0w = true := (scan_valid_pairs rows active43 b0w b0wq b0w_scan_active43).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active43 b0w b0wq b0w_scan_active43).2
private def b1w : Weights := [(12,mw29),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(20,mw28),(22,mw25)]
private def b1wq : List (ℤ × Form) := [(mw29,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw28,AlphaNonzeroCrossRowTable.r20.form),(mw25,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active43 : scanOk active43 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active43 : valid rows active43 b1w = true := (scan_valid_pairs rows active43 b1w b1wq b1w_scan_active43).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active43 b1w b1wq b1w_scan_active43).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 (b0w ++ (b1w ++ (wb13)))
    (b0wq ++ (b1wq ++ (wb13q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active43, b1w_valid_active43, wb13_valid_active43⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb13q_eq])
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(8,mw28),(10,mw25),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r8.form),(mw25,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active44 : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active44 : valid rows active44 b0w = true := (scan_valid_pairs rows active44 b0w b0wq b0w_scan_active44).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active44 b0w b0wq b0w_scan_active44).2
private def b1w : Weights := [(12,mw30),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(21,mw28),(23,mw27)]
private def b1wq : List (ℤ × Form) := [(mw30,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw28,AlphaNonzeroCrossRowTable.r21.form),(mw27,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active44 : scanOk active44 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active44 : valid rows active44 b1w = true := (scan_valid_pairs rows active44 b1w b1wq b1w_scan_active44).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active44 b1w b1wq b1w_scan_active44).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 (b0w ++ (b1w ++ (wb13)))
    (b0wq ++ (b1wq ++ (wb13q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active44, b1w_valid_active44, wb13_valid_active44⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb13q_eq])
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(8,mw28),(9,mw28),(10,mw25),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r8.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(mw25,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active45 : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active45 : valid rows active45 b0w = true := (scan_valid_pairs rows active45 b0w b0wq b0w_scan_active45).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active45 b0w b0wq b0w_scan_active45).2
private def b1w : Weights := [(12,mw29),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(22,mw25),(23,mw27)]
private def b1wq : List (ℤ × Form) := [(mw29,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw25,AlphaNonzeroCrossRowTable.r22.form),(mw27,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active45 : scanOk active45 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active45 : valid rows active45 b1w = true := (scan_valid_pairs rows active45 b1w b1wq b1w_scan_active45).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active45 b1w b1wq b1w_scan_active45).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 (b0w ++ (b1w ++ (wb13)))
    (b0wq ++ (b1wq ++ (wb13q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active45, b1w_valid_active45, wb13_valid_active45⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb13q_eq])
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw28),(10,mw30),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw28,AlphaNonzeroCrossRowTable.r9.form),(mw30,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active46 : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active46 : valid rows active46 b0w = true := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).2
private def b1w : Weights := [(12,mw30),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(21,mw28)]
private def b1wq : List (ℤ × Form) := [(mw30,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw28,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active46 : scanOk active46 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active46 : valid rows active46 b1w = true := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 (b0w ++ (b1w ++ (wb14)))
    (b0wq ++ (b1wq ++ (wb14q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active46, b1w_valid_active46, wb14_valid_active46⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb14q_eq])
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,mw21),(5,mw22),(6,mw23),(9,mw29),(10,mw30),(11,mw24)]
private def b0wq : List (ℤ × Form) := [(mw18,AlphaNonzeroCrossRowTable.r0.form),(mw19,AlphaNonzeroCrossRowTable.r1.form),(mw20,AlphaNonzeroCrossRowTable.r2.form),(mw21,AlphaNonzeroCrossRowTable.r3.form),(mw22,AlphaNonzeroCrossRowTable.r5.form),(mw23,AlphaNonzeroCrossRowTable.r6.form),(mw29,AlphaNonzeroCrossRowTable.r9.form),(mw30,AlphaNonzeroCrossRowTable.r10.form),(mw24,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active47 : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active47 : valid rows active47 b0w = true := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).2
private def b1w : Weights := [(12,mw29),(13,mw26),(14,mw27),(15,mw28),(16,mw28),(17,mw29),(22,mw25)]
private def b1wq : List (ℤ × Form) := [(mw29,AlphaNonzeroCrossRowTable.r12.form),(mw26,AlphaNonzeroCrossRowTable.r13.form),(mw27,AlphaNonzeroCrossRowTable.r14.form),(mw28,AlphaNonzeroCrossRowTable.r15.form),(mw28,AlphaNonzeroCrossRowTable.r16.form),(mw29,AlphaNonzeroCrossRowTable.r17.form),(mw25,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active47 : scanOk active47 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active47 : valid rows active47 b1w = true := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 (b0w ++ (b1w ++ (wb14)))
    (b0wq ++ (b1wq ++ (wb14q)))
    5429949981731640937 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active47, b1w_valid_active47, wb14_valid_active47⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb14q_eq])
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(10,7456318068414747),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(7456318068414747,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active48 : scanOk active48 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active48 : valid rows active48 b0w = true := (scan_valid_pairs rows active48 b0w b0wq b0w_scan_active48).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active48 b0w b0wq b0w_scan_active48).2
private def b1w : Weights := [(12,mw38),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(20,mw41),(21,mw41)]
private def b1wq : List (ℤ × Form) := [(mw38,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw41,AlphaNonzeroCrossRowTable.r20.form),(mw41,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active48 : scanOk active48 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active48 : valid rows active48 b1w = true := (scan_valid_pairs rows active48 b1w b1wq b1w_scan_active48).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active48 b1w b1wq b1w_scan_active48).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 (b0w ++ (b1w ++ (wb15)))
    (b0wq ++ (b1wq ++ (wb15q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active48, b1w_valid_active48, wb15_valid_active48⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb15q_eq])
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw41),(10,7456318068414747),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(7456318068414747,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active49 : scanOk active49 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active49 : valid rows active49 b0w = true := (scan_valid_pairs rows active49 b0w b0wq b0w_scan_active49).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active49 b0w b0wq b0w_scan_active49).2
private def b1w : Weights := [(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(20,mw41),(22,mw38)]
private def b1wq : List (ℤ × Form) := [(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw41,AlphaNonzeroCrossRowTable.r20.form),(mw38,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active49 : scanOk active49 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active49 : valid rows active49 b1w = true := (scan_valid_pairs rows active49 b1w b1wq b1w_scan_active49).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active49 b1w b1wq b1w_scan_active49).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 (b0w ++ (b1w ++ (wb15)))
    (b0wq ++ (b1wq ++ (wb15q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active49, b1w_valid_active49, wb15_valid_active49⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb15q_eq])
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(8,mw41),(10,4615815947113891),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r8.form),(4615815947113891,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active50 : scanOk active50 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active50 : valid rows active50 b0w = true := (scan_valid_pairs rows active50 b0w b0wq b0w_scan_active50).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active50 b0w b0wq b0w_scan_active50).2
private def b1w : Weights := [(12,mw38),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(21,mw41),(23,mw40)]
private def b1wq : List (ℤ × Form) := [(mw38,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw41,AlphaNonzeroCrossRowTable.r21.form),(mw40,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active50 : scanOk active50 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active50 : valid rows active50 b1w = true := (scan_valid_pairs rows active50 b1w b1wq b1w_scan_active50).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active50 b1w b1wq b1w_scan_active50).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 (b0w ++ (b1w ++ (wb15)))
    (b0wq ++ (b1wq ++ (wb15q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active50, b1w_valid_active50, wb15_valid_active50⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb15q_eq])
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(8,mw41),(9,mw41),(10,4615815947113891),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r8.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(4615815947113891,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active51 : scanOk active51 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active51 : valid rows active51 b0w = true := (scan_valid_pairs rows active51 b0w b0wq b0w_scan_active51).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active51 b0w b0wq b0w_scan_active51).2
private def b1w : Weights := [(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(22,mw38),(23,mw40)]
private def b1wq : List (ℤ × Form) := [(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw38,AlphaNonzeroCrossRowTable.r22.form),(mw40,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active51 : scanOk active51 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active51 : valid rows active51 b1w = true := (scan_valid_pairs rows active51 b1w b1wq b1w_scan_active51).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active51 b1w b1wq b1w_scan_active51).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 (b0w ++ (b1w ++ (wb15)))
    (b0wq ++ (b1wq ++ (wb15q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active51, b1w_valid_active51, wb15_valid_active51⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb15q_eq])
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw41),(10,6036067007764319),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(6036067007764319,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active52 : scanOk active52 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active52 : valid rows active52 b0w = true := (scan_valid_pairs rows active52 b0w b0wq b0w_scan_active52).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active52 b0w b0wq b0w_scan_active52).2
private def b1w : Weights := [(12,mw38),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(21,mw41)]
private def b1wq : List (ℤ × Form) := [(mw38,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw41,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active52 : scanOk active52 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active52 : valid rows active52 b1w = true := (scan_valid_pairs rows active52 b1w b1wq b1w_scan_active52).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active52 b1w b1wq b1w_scan_active52).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 (b0w ++ (b1w ++ (wb16)))
    (b0wq ++ (b1wq ++ (wb16q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active52, b1w_valid_active52, wb16_valid_active52⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb16q_eq])
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw42),(10,6036067007764319),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw42,AlphaNonzeroCrossRowTable.r9.form),(6036067007764319,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active53 : scanOk active53 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active53 : valid rows active53 b0w = true := (scan_valid_pairs rows active53 b0w b0wq b0w_scan_active53).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active53 b0w b0wq b0w_scan_active53).2
private def b1w : Weights := [(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(19,mw40),(22,mw38)]
private def b1wq : List (ℤ × Form) := [(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw40,AlphaNonzeroCrossRowTable.r19.form),(mw38,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active53 : scanOk active53 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active53 : valid rows active53 b1w = true := (scan_valid_pairs rows active53 b1w b1wq b1w_scan_active53).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active53 b1w b1wq b1w_scan_active53).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 (b0w ++ (b1w ++ (wb16)))
    (b0wq ++ (b1wq ++ (wb16q)))
    42469240400789392305 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active53, b1w_valid_active53, wb16_valid_active53⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb16q_eq])
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(10,3195564886463463),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(3195564886463463,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active54 : scanOk active54 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active54 : valid rows active54 b0w = true := (scan_valid_pairs rows active54 b0w b0wq b0w_scan_active54).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active54 b0w b0wq b0w_scan_active54).2
private def b1w : Weights := [(12,mw43),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(20,mw41),(21,mw41)]
private def b1wq : List (ℤ × Form) := [(mw43,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw41,AlphaNonzeroCrossRowTable.r20.form),(mw41,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active54 : scanOk active54 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active54 : valid rows active54 b1w = true := (scan_valid_pairs rows active54 b1w b1wq b1w_scan_active54).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active54 b1w b1wq b1w_scan_active54).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 (b0w ++ (b1w ++ (wb17)))
    (b0wq ++ (b1wq ++ (wb17q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active54, b1w_valid_active54, wb17_valid_active54⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb17q_eq])
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw41),(10,3195564886463463),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(3195564886463463,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active55 : scanOk active55 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active55 : valid rows active55 b0w = true := (scan_valid_pairs rows active55 b0w b0wq b0w_scan_active55).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active55 b0w b0wq b0w_scan_active55).2
private def b1w : Weights := [(12,mw42),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(20,mw41),(22,mw38)]
private def b1wq : List (ℤ × Form) := [(mw42,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw41,AlphaNonzeroCrossRowTable.r20.form),(mw38,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active55 : scanOk active55 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active55 : valid rows active55 b1w = true := (scan_valid_pairs rows active55 b1w b1wq b1w_scan_active55).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active55 b1w b1wq b1w_scan_active55).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 (b0w ++ (b1w ++ (wb17)))
    (b0wq ++ (b1wq ++ (wb17q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active55, b1w_valid_active55, wb17_valid_active55⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb17q_eq])
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(8,mw41),(10,mw38),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r8.form),(mw38,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active56 : scanOk active56 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active56 : valid rows active56 b0w = true := (scan_valid_pairs rows active56 b0w b0wq b0w_scan_active56).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active56 b0w b0wq b0w_scan_active56).2
private def b1w : Weights := [(12,mw43),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(21,mw41),(23,mw40)]
private def b1wq : List (ℤ × Form) := [(mw43,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw41,AlphaNonzeroCrossRowTable.r21.form),(mw40,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active56 : scanOk active56 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active56 : valid rows active56 b1w = true := (scan_valid_pairs rows active56 b1w b1wq b1w_scan_active56).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active56 b1w b1wq b1w_scan_active56).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 (b0w ++ (b1w ++ (wb17)))
    (b0wq ++ (b1wq ++ (wb17q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active56, b1w_valid_active56, wb17_valid_active56⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb17q_eq])
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(8,mw41),(9,mw41),(10,mw38),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r8.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(mw38,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active57 : scanOk active57 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active57 : valid rows active57 b0w = true := (scan_valid_pairs rows active57 b0w b0wq b0w_scan_active57).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active57 b0w b0wq b0w_scan_active57).2
private def b1w : Weights := [(12,mw42),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(22,mw38),(23,mw40)]
private def b1wq : List (ℤ × Form) := [(mw42,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw38,AlphaNonzeroCrossRowTable.r22.form),(mw40,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active57 : scanOk active57 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active57 : valid rows active57 b1w = true := (scan_valid_pairs rows active57 b1w b1wq b1w_scan_active57).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active57 b1w b1wq b1w_scan_active57).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 (b0w ++ (b1w ++ (wb17)))
    (b0wq ++ (b1wq ++ (wb17q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active57, b1w_valid_active57, wb17_valid_active57⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb17q_eq])
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw41),(10,mw43),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw41,AlphaNonzeroCrossRowTable.r9.form),(mw43,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active58 : scanOk active58 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active58 : valid rows active58 b0w = true := (scan_valid_pairs rows active58 b0w b0wq b0w_scan_active58).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active58 b0w b0wq b0w_scan_active58).2
private def b1w : Weights := [(12,mw43),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(21,mw41)]
private def b1wq : List (ℤ × Form) := [(mw43,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw41,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active58 : scanOk active58 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active58 : valid rows active58 b1w = true := (scan_valid_pairs rows active58 b1w b1wq b1w_scan_active58).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active58 b1w b1wq b1w_scan_active58).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 (b0w ++ (b1w ++ (wb18)))
    (b0wq ++ (b1wq ++ (wb18q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active58, b1w_valid_active58, wb18_valid_active58⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb18q_eq])
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b0w : Weights := [(0,mw31),(1,mw32),(2,mw33),(3,mw34),(5,mw35),(6,mw36),(9,mw42),(10,mw43),(11,mw37)]
private def b0wq : List (ℤ × Form) := [(mw31,AlphaNonzeroCrossRowTable.r0.form),(mw32,AlphaNonzeroCrossRowTable.r1.form),(mw33,AlphaNonzeroCrossRowTable.r2.form),(mw34,AlphaNonzeroCrossRowTable.r3.form),(mw35,AlphaNonzeroCrossRowTable.r5.form),(mw36,AlphaNonzeroCrossRowTable.r6.form),(mw42,AlphaNonzeroCrossRowTable.r9.form),(mw43,AlphaNonzeroCrossRowTable.r10.form),(mw37,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active59 : scanOk active59 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active59 : valid rows active59 b0w = true := (scan_valid_pairs rows active59 b0w b0wq b0w_scan_active59).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active59 b0w b0wq b0w_scan_active59).2
private def b1w : Weights := [(12,mw42),(13,mw39),(14,mw40),(15,mw41),(16,mw41),(17,mw42),(22,mw38)]
private def b1wq : List (ℤ × Form) := [(mw42,AlphaNonzeroCrossRowTable.r12.form),(mw39,AlphaNonzeroCrossRowTable.r13.form),(mw40,AlphaNonzeroCrossRowTable.r14.form),(mw41,AlphaNonzeroCrossRowTable.r15.form),(mw41,AlphaNonzeroCrossRowTable.r16.form),(mw42,AlphaNonzeroCrossRowTable.r17.form),(mw38,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active59 : scanOk active59 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active59 : valid rows active59 b1w = true := (scan_valid_pairs rows active59 b1w b1wq b1w_scan_active59).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active59 b1w b1wq b1w_scan_active59).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 (b0w ++ (b1w ++ (wb18)))
    (b0wq ++ (b1wq ++ (wb18q)))
    42467820149728741877 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active59, b1w_valid_active59, wb18_valid_active59⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb18q_eq])
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(10,7456308424893741),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(7456308424893741,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active60 : scanOk active60 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active60 : valid rows active60 b0w = true := (scan_valid_pairs rows active60 b0w b0wq b0w_scan_active60).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active60 b0w b0wq b0w_scan_active60).2
private def b1w : Weights := [(12,mw51),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(20,mw54),(21,mw54)]
private def b1wq : List (ℤ × Form) := [(mw51,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw54,AlphaNonzeroCrossRowTable.r20.form),(mw54,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active60 : scanOk active60 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active60 : valid rows active60 b1w = true := (scan_valid_pairs rows active60 b1w b1wq b1w_scan_active60).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active60 b1w b1wq b1w_scan_active60).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 (b0w ++ (b1w ++ (wb19)))
    (b0wq ++ (b1wq ++ (wb19q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active60, b1w_valid_active60, wb19_valid_active60⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb19q_eq])
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw54),(10,7456308424893741),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(7456308424893741,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active61 : scanOk active61 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active61 : valid rows active61 b0w = true := (scan_valid_pairs rows active61 b0w b0wq b0w_scan_active61).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active61 b0w b0wq b0w_scan_active61).2
private def b1w : Weights := [(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(20,mw54),(22,mw51)]
private def b1wq : List (ℤ × Form) := [(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw54,AlphaNonzeroCrossRowTable.r20.form),(mw51,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active61 : scanOk active61 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active61 : valid rows active61 b1w = true := (scan_valid_pairs rows active61 b1w b1wq b1w_scan_active61).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active61 b1w b1wq b1w_scan_active61).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 (b0w ++ (b1w ++ (wb19)))
    (b0wq ++ (b1wq ++ (wb19q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active61, b1w_valid_active61, wb19_valid_active61⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb19q_eq])
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(8,mw54),(10,4615809977315173),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r8.form),(4615809977315173,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active62 : scanOk active62 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active62 : valid rows active62 b0w = true := (scan_valid_pairs rows active62 b0w b0wq b0w_scan_active62).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active62 b0w b0wq b0w_scan_active62).2
private def b1w : Weights := [(12,mw51),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(21,mw54),(23,mw53)]
private def b1wq : List (ℤ × Form) := [(mw51,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw54,AlphaNonzeroCrossRowTable.r21.form),(mw53,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active62 : scanOk active62 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active62 : valid rows active62 b1w = true := (scan_valid_pairs rows active62 b1w b1wq b1w_scan_active62).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active62 b1w b1wq b1w_scan_active62).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 (b0w ++ (b1w ++ (wb19)))
    (b0wq ++ (b1wq ++ (wb19q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active62, b1w_valid_active62, wb19_valid_active62⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb19q_eq])
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(8,mw54),(9,mw54),(10,4615809977315173),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r8.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(4615809977315173,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active63 : scanOk active63 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active63 : valid rows active63 b0w = true := (scan_valid_pairs rows active63 b0w b0wq b0w_scan_active63).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active63 b0w b0wq b0w_scan_active63).2
private def b1w : Weights := [(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(22,mw51),(23,mw53)]
private def b1wq : List (ℤ × Form) := [(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw51,AlphaNonzeroCrossRowTable.r22.form),(mw53,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active63 : scanOk active63 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active63 : valid rows active63 b1w = true := (scan_valid_pairs rows active63 b1w b1wq b1w_scan_active63).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active63 b1w b1wq b1w_scan_active63).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 (b0w ++ (b1w ++ (wb19)))
    (b0wq ++ (b1wq ++ (wb19q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active63, b1w_valid_active63, wb19_valid_active63⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb19q_eq])
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw54),(10,6036059201104457),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(6036059201104457,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active64 : scanOk active64 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active64 : valid rows active64 b0w = true := (scan_valid_pairs rows active64 b0w b0wq b0w_scan_active64).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active64 b0w b0wq b0w_scan_active64).2
private def b1w : Weights := [(12,mw51),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(21,mw54)]
private def b1wq : List (ℤ × Form) := [(mw51,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw54,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active64 : scanOk active64 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active64 : valid rows active64 b1w = true := (scan_valid_pairs rows active64 b1w b1wq b1w_scan_active64).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active64 b1w b1wq b1w_scan_active64).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 (b0w ++ (b1w ++ (wb20)))
    (b0wq ++ (b1wq ++ (wb20q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active64, b1w_valid_active64, wb20_valid_active64⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb20q_eq])
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw55),(10,6036059201104457),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw55,AlphaNonzeroCrossRowTable.r9.form),(6036059201104457,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active65 : scanOk active65 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active65 : valid rows active65 b0w = true := (scan_valid_pairs rows active65 b0w b0wq b0w_scan_active65).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active65 b0w b0wq b0w_scan_active65).2
private def b1w : Weights := [(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(19,mw53),(22,mw51)]
private def b1wq : List (ℤ × Form) := [(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw53,AlphaNonzeroCrossRowTable.r19.form),(mw51,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active65 : scanOk active65 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active65 : valid rows active65 b1w = true := (scan_valid_pairs rows active65 b1w b1wq b1w_scan_active65).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active65 b1w b1wq b1w_scan_active65).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 (b0w ++ (b1w ++ (wb20)))
    (b0wq ++ (b1wq ++ (wb20q)))
    43441019814026217159 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active65, b1w_valid_active65, wb20_valid_active65⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb20q_eq])
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(10,3195560753525889),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(3195560753525889,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active66 : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active66 : valid rows active66 b0w = true := (scan_valid_pairs rows active66 b0w b0wq b0w_scan_active66).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active66 b0w b0wq b0w_scan_active66).2
private def b1w : Weights := [(12,mw56),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(20,mw54),(21,mw54)]
private def b1wq : List (ℤ × Form) := [(mw56,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw54,AlphaNonzeroCrossRowTable.r20.form),(mw54,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active66 : scanOk active66 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active66 : valid rows active66 b1w = true := (scan_valid_pairs rows active66 b1w b1wq b1w_scan_active66).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active66 b1w b1wq b1w_scan_active66).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active66, b1w_valid_active66, wb21_valid_active66⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw54),(10,3195560753525889),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(3195560753525889,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active67 : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active67 : valid rows active67 b0w = true := (scan_valid_pairs rows active67 b0w b0wq b0w_scan_active67).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active67 b0w b0wq b0w_scan_active67).2
private def b1w : Weights := [(12,mw55),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(20,mw54),(22,mw51)]
private def b1wq : List (ℤ × Form) := [(mw55,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw54,AlphaNonzeroCrossRowTable.r20.form),(mw51,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active67 : scanOk active67 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active67 : valid rows active67 b1w = true := (scan_valid_pairs rows active67 b1w b1wq b1w_scan_active67).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active67 b1w b1wq b1w_scan_active67).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active67, b1w_valid_active67, wb21_valid_active67⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(8,mw54),(10,mw51),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r8.form),(mw51,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active68 : scanOk active68 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active68 : valid rows active68 b0w = true := (scan_valid_pairs rows active68 b0w b0wq b0w_scan_active68).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active68 b0w b0wq b0w_scan_active68).2
private def b1w : Weights := [(12,mw56),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(21,mw54),(23,mw53)]
private def b1wq : List (ℤ × Form) := [(mw56,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw54,AlphaNonzeroCrossRowTable.r21.form),(mw53,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active68 : scanOk active68 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active68 : valid rows active68 b1w = true := (scan_valid_pairs rows active68 b1w b1wq b1w_scan_active68).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active68 b1w b1wq b1w_scan_active68).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active68, b1w_valid_active68, wb21_valid_active68⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(8,mw54),(9,mw54),(10,mw51),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r8.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(mw51,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active69 : scanOk active69 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active69 : valid rows active69 b0w = true := (scan_valid_pairs rows active69 b0w b0wq b0w_scan_active69).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active69 b0w b0wq b0w_scan_active69).2
private def b1w : Weights := [(12,mw55),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(22,mw51),(23,mw53)]
private def b1wq : List (ℤ × Form) := [(mw55,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw51,AlphaNonzeroCrossRowTable.r22.form),(mw53,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b1w_scan_active69 : scanOk active69 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active69 : valid rows active69 b1w = true := (scan_valid_pairs rows active69 b1w b1wq b1w_scan_active69).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active69 b1w b1wq b1w_scan_active69).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 (b0w ++ (b1w ++ (wb21)))
    (b0wq ++ (b1wq ++ (wb21q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active69, b1w_valid_active69, wb21_valid_active69⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb21q_eq])
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw54),(10,mw56),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw54,AlphaNonzeroCrossRowTable.r9.form),(mw56,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active70 : scanOk active70 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active70 : valid rows active70 b0w = true := (scan_valid_pairs rows active70 b0w b0wq b0w_scan_active70).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active70 b0w b0wq b0w_scan_active70).2
private def b1w : Weights := [(12,mw56),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(21,mw54)]
private def b1wq : List (ℤ × Form) := [(mw56,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw54,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b1w_scan_active70 : scanOk active70 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active70 : valid rows active70 b1w = true := (scan_valid_pairs rows active70 b1w b1wq b1w_scan_active70).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active70 b1w b1wq b1w_scan_active70).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 (b0w ++ (b1w ++ (wb22)))
    (b0wq ++ (b1wq ++ (wb22q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active70, b1w_valid_active70, wb22_valid_active70⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb22q_eq])
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b0w : Weights := [(0,mw44),(1,mw45),(2,mw46),(3,mw47),(5,mw48),(6,mw49),(9,mw55),(10,mw56),(11,mw50)]
private def b0wq : List (ℤ × Form) := [(mw44,AlphaNonzeroCrossRowTable.r0.form),(mw45,AlphaNonzeroCrossRowTable.r1.form),(mw46,AlphaNonzeroCrossRowTable.r2.form),(mw47,AlphaNonzeroCrossRowTable.r3.form),(mw48,AlphaNonzeroCrossRowTable.r5.form),(mw49,AlphaNonzeroCrossRowTable.r6.form),(mw55,AlphaNonzeroCrossRowTable.r9.form),(mw56,AlphaNonzeroCrossRowTable.r10.form),(mw50,AlphaNonzeroCrossRowTable.r11.form)]
private theorem b0w_scan_active71 : scanOk active71 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active71 : valid rows active71 b0w = true := (scan_valid_pairs rows active71 b0w b0wq b0w_scan_active71).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active71 b0w b0wq b0w_scan_active71).2
private def b1w : Weights := [(12,mw55),(13,mw52),(14,mw53),(15,mw54),(16,mw54),(17,mw55),(22,mw51)]
private def b1wq : List (ℤ × Form) := [(mw55,AlphaNonzeroCrossRowTable.r12.form),(mw52,AlphaNonzeroCrossRowTable.r13.form),(mw53,AlphaNonzeroCrossRowTable.r14.form),(mw54,AlphaNonzeroCrossRowTable.r15.form),(mw54,AlphaNonzeroCrossRowTable.r16.form),(mw55,AlphaNonzeroCrossRowTable.r17.form),(mw51,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b1w_scan_active71 : scanOk active71 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active71 : valid rows active71 b1w = true := (scan_valid_pairs rows active71 b1w b1wq b1w_scan_active71).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active71 b1w b1wq b1w_scan_active71).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 (b0w ++ (b1w ++ (wb22)))
    (b0wq ++ (b1wq ++ (wb22q)))
    43439599564802427875 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active71, b1w_valid_active71, wb22_valid_active71⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb22q_eq])
    (by decide +kernel)
end case71
end alphaNonzeroCross
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaNonzeroCross

-- merged module BetaKernelAlphaNonzeroCrossRows
section Merged_BetaKernelAlphaNonzeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross
open AlphaNonzeroCrossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaNonzeroCross.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaNonzeroCross.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaNonzeroCross.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaNonzeroCross.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaNonzeroCross.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaNonzeroCross.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaNonzeroCross.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaNonzeroCross.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaNonzeroCross.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaNonzeroCross.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaNonzeroCross.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaNonzeroCross.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaNonzeroCross.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaNonzeroCross.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaNonzeroCross.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaNonzeroCross.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaNonzeroCross.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaNonzeroCross.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaNonzeroCross.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaNonzeroCross.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaNonzeroCross.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaNonzeroCross.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaNonzeroCross.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaNonzeroCross.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaNonzeroCross.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaNonzeroCross.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaNonzeroCross.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaNonzeroCross.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaNonzeroCross.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaNonzeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaNonzeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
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
  row16 : Predicate16 x
  row17 : Predicate17 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate23 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate27 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate28 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case48.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active48,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate29 x hx p
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case49.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active49,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case50.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active50,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case51.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active51,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case52.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active52,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case53.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active53,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case54.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active54,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case55.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active55,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case56.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active56,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case57.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active57,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case58.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active58,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case59.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active59,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case60.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active60,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate30 x hx p
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case61.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active61,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case62.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active62,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case63.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active63,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case64.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active64,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case65.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active65,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case66.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active66,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case67.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active67,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case68.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active68,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case69.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active69,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case70.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active70,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case71.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active71,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.alphaNonzeroCross.Holds x i.val by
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
    · exact predicate16 x hx source.row16
    · exact predicate17 x hx source.row17
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v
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
  · exact exclude_case48 x hx rows p h u v
  · exact exclude_case49 x hx rows p h u v
  · exact exclude_case50 x hx rows p h u v
  · exact exclude_case51 x hx rows p h u v
  · exact exclude_case52 x hx rows p h u v
  · exact exclude_case53 x hx rows p h u v
  · exact exclude_case54 x hx rows p h u v
  · exact exclude_case55 x hx rows p h u v
  · exact exclude_case56 x hx rows p h u v
  · exact exclude_case57 x hx rows p h u v
  · exact exclude_case58 x hx rows p h u v
  · exact exclude_case59 x hx rows p h u v
  · exact exclude_case60 x hx rows p h u v
  · exact exclude_case61 x hx rows p h u v
  · exact exclude_case62 x hx rows p h u v
  · exact exclude_case63 x hx rows p h u v
  · exact exclude_case64 x hx rows p h u v
  · exact exclude_case65 x hx rows p h u v
  · exact exclude_case66 x hx rows p h u v
  · exact exclude_case67 x hx rows p h u v
  · exact exclude_case68 x hx rows p h u v
  · exact exclude_case69 x hx rows p h u v
  · exact exclude_case70 x hx rows p h u v
  · exact exclude_case71 x hx rows p h u v
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross

end Merged_BetaKernelAlphaNonzeroCrossRows
