import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaDiscriminant
section Merged_BetaKernelAlphaDiscriminant
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaDiscriminantRowTable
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
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 4 z z) z)) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .le⟩
def r17 : Row := ⟨(n 1048576 (n 0 (n (-6) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-2) z z) (n (-2) z z)))), .le⟩
def r18 : Row := ⟨(n 5242880 (n 0 (n (-23) (n 0 (n (-1) z z) z) (n (-5) (n (-2) z z) z)) (n 0 (n 0 (n (-4) z z) z) (n 5 z z))) (n 0 z (n 20 (n (-5) z z) z))), .le⟩
def r19 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r27 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r28 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r29 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r30 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end AlphaDiscriminantRowTable
namespace alphaDiscriminant
open AlphaDiscriminantRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,22].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,23].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,22,24].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,23,24].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,21,22,25].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,21,23,25].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,22,24,25].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,23,24,25].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,21,22,26].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [20,21,23,26].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,22,24,26].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [20,23,24,26].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [21,22,25,26].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [21,23,25,26].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [22,24,25,26].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [23,24,25,26].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [20,21,22,27].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [20,21,23,27].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [20,22,24,27].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [20,23,24,27].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [21,22,25,27].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [21,23,25,27].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [22,24,25,27].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [23,24,25,27].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,22,28].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,21,23,28].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,22,24,28].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [20,23,24,28].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [21,22,25,28].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [21,23,25,28].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [22,24,25,28].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [23,24,25,28].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,21,22,29].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [20,21,23,29].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [20,22,24,29].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [20,23,24,29].contains i
def active36 (i : ℕ) : Bool := (i < 19) || [21,22,25,29].contains i
def active37 (i : ℕ) : Bool := (i < 19) || [21,23,25,29].contains i
def active38 (i : ℕ) : Bool := (i < 19) || [22,24,25,29].contains i
def active39 (i : ℕ) : Bool := (i < 19) || [23,24,25,29].contains i
def active40 (i : ℕ) : Bool := (i < 19) || [20,21,22,30].contains i
def active41 (i : ℕ) : Bool := (i < 19) || [20,21,23,30].contains i
def active42 (i : ℕ) : Bool := (i < 19) || [20,22,24,30].contains i
def active43 (i : ℕ) : Bool := (i < 19) || [20,23,24,30].contains i
def active44 (i : ℕ) : Bool := (i < 19) || [21,22,25,30].contains i
def active45 (i : ℕ) : Bool := (i < 19) || [21,23,25,30].contains i
def active46 (i : ℕ) : Bool := (i < 19) || [22,24,25,30].contains i
def active47 (i : ℕ) : Bool := (i < 19) || [23,24,25,30].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := -4922
def mw1 : ℤ := 10372483905551930
def mw2 : ℤ := 1100755759521622
def mw3 : ℤ := 754901671347804
def mw4 : ℤ := 118337368184
def mw5 : ℤ := -6746192581283050
def mw6 : ℤ := 8166443651026850
def mw7 : ℤ := 710125534871900
def mw8 : ℤ := 1775313837179750
def mw9 : ℤ := 177531383717975
def mw10 : ℤ := 355062767435950
def mw11 : ℤ := 236674736368
def mw12 : ℤ := 1420251069743800
def mw13 : ℤ := 4438284592949375
def mw14 : ℤ := 887656918589875
def mw15 : ℤ := 2130376604615700
def mw16 : ℤ := 532594151153925
def mw17 : ℤ := 1065188302307850
def mw18 : ℤ := 2593149391020528
def mw19 : ℤ := 275220352342128
def mw20 : ℤ := 189296865541516
def mw21 : ℤ := -1686545964048154
def mw22 : ℤ := 2041608272268818
def mw23 : ℤ := 177531154110332
def mw24 : ℤ := 443827885275830
def mw25 : ℤ := 44382788527583
def mw26 : ℤ := 88765577055166
def mw27 : ℤ := 355062308220664
def mw28 : ℤ := 1109569713189575
def mw29 : ℤ := 221913942637915
def mw30 : ℤ := 532593462330996
def mw31 : ℤ := 133148365582749
def mw32 : ℤ := 20744967678285330
def mw33 : ℤ := 2201511504950622
def mw34 : ℤ := 1509803333027852
def mw35 : ℤ := -13492385076179066
def mw36 : ℤ := 16332887197479922
def mw37 : ℤ := 1420251060650428
def mw38 : ℤ := 3550627651626070
def mw39 : ℤ := 355062765162607
def mw40 : ℤ := 710125530325214
def mw41 : ℤ := 2840502121300856
def mw42 : ℤ := 8876569129065175
def mw43 : ℤ := 1775313825813035
def mw44 : ℤ := 4260753181951284
def mw45 : ℤ := 1065188295487821
def mw46 : ℤ := 2130376590975642
def mw47 : ℤ := 20745194995345694
def mw48 : ℤ := 2201762804644402
def mw49 : ℤ := 1514374914664372
def mw50 : ℤ := 490821139792
def mw51 : ℤ := -13492367625998198
def mw52 : ℤ := 16332866073576766
def mw53 : ℤ := 1420249223789284
def mw54 : ℤ := 3550623059473210
def mw55 : ℤ := 355062305947321
def mw56 : ℤ := 710124611894642
def mw57 : ℤ := 2840498447578568
def mw58 : ℤ := 8876557648683025
def mw59 : ℤ := 1775311529736605
def mw60 : ℤ := 4260747671367852
def mw61 : ℤ := 1065186917841963
def mw62 : ℤ := 2130373835683926
def wb0 : Weights := [(2,40620),(4,4922),(6,mw0),(7,6206),(8,428),(10,2140),(11,1926)]
def wb0q : List (ℤ × Form) := [(40620,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6206,AlphaDiscriminantRowTable.r7.form),(428,AlphaDiscriminantRowTable.r8.form),(2140,AlphaDiscriminantRowTable.r10.form),(1926,AlphaDiscriminantRowTable.r11.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(12,214),(13,-428),(15,107),(16,107),(17,428),(18,214),(19,23),(20,1070),(22,428)]
def wb1q : List (ℤ × Form) := [(214,AlphaDiscriminantRowTable.r12.form),(-428,AlphaDiscriminantRowTable.r13.form),(107,AlphaDiscriminantRowTable.r15.form),(107,AlphaDiscriminantRowTable.r16.form),(428,AlphaDiscriminantRowTable.r17.form),(214,AlphaDiscriminantRowTable.r18.form),(23,AlphaDiscriminantRowTable.r19.form),(1070,AlphaDiscriminantRowTable.r20.form),(428,AlphaDiscriminantRowTable.r22.form)]
theorem wb1_scan_active0 : scanOk active0 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0 : valid rows active0 wb1 = true := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).2
theorem wb1_scan_active2 : scanOk active2 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active2 : valid rows active2 wb1 = true := (scan_valid_pairs rows active2 wb1 wb1q wb1_scan_active2).1
def wb2 : Weights := [(2,40620),(4,4922),(6,mw0),(7,6206),(8,428),(9,428),(10,2140),(11,1926)]
def wb2q : List (ℤ × Form) := [(40620,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6206,AlphaDiscriminantRowTable.r7.form),(428,AlphaDiscriminantRowTable.r8.form),(428,AlphaDiscriminantRowTable.r9.form),(2140,AlphaDiscriminantRowTable.r10.form),(1926,AlphaDiscriminantRowTable.r11.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(13,-428),(15,107),(16,107),(17,428),(18,214),(19,23),(20,1070),(23,214)]
def wb3q : List (ℤ × Form) := [(-428,AlphaDiscriminantRowTable.r13.form),(107,AlphaDiscriminantRowTable.r15.form),(107,AlphaDiscriminantRowTable.r16.form),(428,AlphaDiscriminantRowTable.r17.form),(214,AlphaDiscriminantRowTable.r18.form),(23,AlphaDiscriminantRowTable.r19.form),(1070,AlphaDiscriminantRowTable.r20.form),(214,AlphaDiscriminantRowTable.r23.form)]
theorem wb3_scan_active1 : scanOk active1 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active1 : valid rows active1 wb3 = true := (scan_valid_pairs rows active1 wb3 wb3q wb3_scan_active1).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active1 wb3 wb3q wb3_scan_active1).2
theorem wb3_scan_active3 : scanOk active3 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active3 : valid rows active3 wb3 = true := (scan_valid_pairs rows active3 wb3 wb3q wb3_scan_active3).1
def wb4 : Weights := [(2,40620),(4,4922),(6,mw0),(7,6206),(8,428),(10,535),(11,1926)]
def wb4q : List (ℤ × Form) := [(40620,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6206,AlphaDiscriminantRowTable.r7.form),(428,AlphaDiscriminantRowTable.r8.form),(535,AlphaDiscriminantRowTable.r10.form),(1926,AlphaDiscriminantRowTable.r11.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(12,749),(13,-428),(15,107),(16,107),(17,428),(18,214),(19,23),(22,428)]
def wb5q : List (ℤ × Form) := [(749,AlphaDiscriminantRowTable.r12.form),(-428,AlphaDiscriminantRowTable.r13.form),(107,AlphaDiscriminantRowTable.r15.form),(107,AlphaDiscriminantRowTable.r16.form),(428,AlphaDiscriminantRowTable.r17.form),(214,AlphaDiscriminantRowTable.r18.form),(23,AlphaDiscriminantRowTable.r19.form),(428,AlphaDiscriminantRowTable.r22.form)]
theorem wb5_scan_active4 : scanOk active4 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active4 : valid rows active4 wb5 = true := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).2
theorem wb5_scan_active6 : scanOk active6 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active6 : valid rows active6 wb5 = true := (scan_valid_pairs rows active6 wb5 wb5q wb5_scan_active6).1
def wb6 : Weights := [(25,1070)]
def wb6q : List (ℤ × Form) := [(1070,AlphaDiscriminantRowTable.r25.form)]
theorem wb6_scan_active4 : scanOk active4 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active4 : valid rows active4 wb6 = true := (scan_valid_pairs rows active4 wb6 wb6q wb6_scan_active4).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows active4 wb6 wb6q wb6_scan_active4).2
theorem wb6_scan_active5 : scanOk active5 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active5 : valid rows active5 wb6 = true := (scan_valid_pairs rows active5 wb6 wb6q wb6_scan_active5).1
theorem wb6_scan_active6 : scanOk active6 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active6 : valid rows active6 wb6 = true := (scan_valid_pairs rows active6 wb6 wb6q wb6_scan_active6).1
theorem wb6_scan_active7 : scanOk active7 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active7 : valid rows active7 wb6 = true := (scan_valid_pairs rows active7 wb6 wb6q wb6_scan_active7).1
def wb7 : Weights := [(2,40620),(4,4922),(6,mw0),(7,6206),(8,428),(9,428),(10,535),(11,1926)]
def wb7q : List (ℤ × Form) := [(40620,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6206,AlphaDiscriminantRowTable.r7.form),(428,AlphaDiscriminantRowTable.r8.form),(428,AlphaDiscriminantRowTable.r9.form),(535,AlphaDiscriminantRowTable.r10.form),(1926,AlphaDiscriminantRowTable.r11.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(12,535),(13,-428),(15,107),(16,107),(17,428),(18,214),(19,23),(23,214)]
def wb8q : List (ℤ × Form) := [(535,AlphaDiscriminantRowTable.r12.form),(-428,AlphaDiscriminantRowTable.r13.form),(107,AlphaDiscriminantRowTable.r15.form),(107,AlphaDiscriminantRowTable.r16.form),(428,AlphaDiscriminantRowTable.r17.form),(214,AlphaDiscriminantRowTable.r18.form),(23,AlphaDiscriminantRowTable.r19.form),(214,AlphaDiscriminantRowTable.r23.form)]
theorem wb8_scan_active5 : scanOk active5 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active5 : valid rows active5 wb8 = true := (scan_valid_pairs rows active5 wb8 wb8q wb8_scan_active5).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows active5 wb8 wb8q wb8_scan_active5).2
theorem wb8_scan_active7 : scanOk active7 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active7 : valid rows active7 wb8 = true := (scan_valid_pairs rows active7 wb8 wb8q wb8_scan_active7).1
def wb9 : Weights := [(2,40580),(4,4922),(5,23),(6,mw0),(7,6171),(8,424),(10,2120),(11,1908)]
def wb9q : List (ℤ × Form) := [(40580,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(23,AlphaDiscriminantRowTable.r5.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6171,AlphaDiscriminantRowTable.r7.form),(424,AlphaDiscriminantRowTable.r8.form),(2120,AlphaDiscriminantRowTable.r10.form),(1908,AlphaDiscriminantRowTable.r11.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(12,212),(13,-424),(15,106),(16,106),(17,424),(18,212),(20,1060),(22,424)]
def wb10q : List (ℤ × Form) := [(212,AlphaDiscriminantRowTable.r12.form),(-424,AlphaDiscriminantRowTable.r13.form),(106,AlphaDiscriminantRowTable.r15.form),(106,AlphaDiscriminantRowTable.r16.form),(424,AlphaDiscriminantRowTable.r17.form),(212,AlphaDiscriminantRowTable.r18.form),(1060,AlphaDiscriminantRowTable.r20.form),(424,AlphaDiscriminantRowTable.r22.form)]
theorem wb10_scan_active10 : scanOk active10 rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_active10 : valid rows active10 wb10 = true := (scan_valid_pairs rows active10 wb10 wb10q wb10_scan_active10).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows active10 wb10 wb10q wb10_scan_active10).2
theorem wb10_scan_active8 : scanOk active8 rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_active8 : valid rows active8 wb10 = true := (scan_valid_pairs rows active8 wb10 wb10q wb10_scan_active8).1
def wb11 : Weights := [(26,23)]
def wb11q : List (ℤ × Form) := [(23,AlphaDiscriminantRowTable.r26.form)]
theorem wb11_scan_active10 : scanOk active10 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active10 : valid rows active10 wb11 = true := (scan_valid_pairs rows active10 wb11 wb11q wb11_scan_active10).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows active10 wb11 wb11q wb11_scan_active10).2
theorem wb11_scan_active11 : scanOk active11 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active11 : valid rows active11 wb11 = true := (scan_valid_pairs rows active11 wb11 wb11q wb11_scan_active11).1
theorem wb11_scan_active8 : scanOk active8 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active8 : valid rows active8 wb11 = true := (scan_valid_pairs rows active8 wb11 wb11q wb11_scan_active8).1
theorem wb11_scan_active9 : scanOk active9 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active9 : valid rows active9 wb11 = true := (scan_valid_pairs rows active9 wb11 wb11q wb11_scan_active9).1
def wb12 : Weights := [(2,40580),(4,4922),(5,23),(6,mw0),(7,6171),(8,424),(9,424),(10,2120),(11,1908)]
def wb12q : List (ℤ × Form) := [(40580,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(23,AlphaDiscriminantRowTable.r5.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6171,AlphaDiscriminantRowTable.r7.form),(424,AlphaDiscriminantRowTable.r8.form),(424,AlphaDiscriminantRowTable.r9.form),(2120,AlphaDiscriminantRowTable.r10.form),(1908,AlphaDiscriminantRowTable.r11.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(13,-424),(15,106),(16,106),(17,424),(18,212),(20,1060),(23,212)]
def wb13q : List (ℤ × Form) := [(-424,AlphaDiscriminantRowTable.r13.form),(106,AlphaDiscriminantRowTable.r15.form),(106,AlphaDiscriminantRowTable.r16.form),(424,AlphaDiscriminantRowTable.r17.form),(212,AlphaDiscriminantRowTable.r18.form),(1060,AlphaDiscriminantRowTable.r20.form),(212,AlphaDiscriminantRowTable.r23.form)]
theorem wb13_scan_active11 : scanOk active11 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active11 : valid rows active11 wb13 = true := (scan_valid_pairs rows active11 wb13 wb13q wb13_scan_active11).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows active11 wb13 wb13q wb13_scan_active11).2
theorem wb13_scan_active9 : scanOk active9 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active9 : valid rows active9 wb13 = true := (scan_valid_pairs rows active9 wb13 wb13q wb13_scan_active9).1
def wb14 : Weights := [(2,40580),(4,4922),(5,23),(6,mw0),(7,6171),(8,424),(10,530),(11,1908)]
def wb14q : List (ℤ × Form) := [(40580,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(23,AlphaDiscriminantRowTable.r5.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6171,AlphaDiscriminantRowTable.r7.form),(424,AlphaDiscriminantRowTable.r8.form),(530,AlphaDiscriminantRowTable.r10.form),(1908,AlphaDiscriminantRowTable.r11.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(12,742),(13,-424),(15,106),(16,106),(17,424),(18,212),(22,424)]
def wb15q : List (ℤ × Form) := [(742,AlphaDiscriminantRowTable.r12.form),(-424,AlphaDiscriminantRowTable.r13.form),(106,AlphaDiscriminantRowTable.r15.form),(106,AlphaDiscriminantRowTable.r16.form),(424,AlphaDiscriminantRowTable.r17.form),(212,AlphaDiscriminantRowTable.r18.form),(424,AlphaDiscriminantRowTable.r22.form)]
theorem wb15_scan_active12 : scanOk active12 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active12 : valid rows active12 wb15 = true := (scan_valid_pairs rows active12 wb15 wb15q wb15_scan_active12).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows active12 wb15 wb15q wb15_scan_active12).2
theorem wb15_scan_active14 : scanOk active14 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active14 : valid rows active14 wb15 = true := (scan_valid_pairs rows active14 wb15 wb15q wb15_scan_active14).1
def wb16 : Weights := [(25,1060),(26,23)]
def wb16q : List (ℤ × Form) := [(1060,AlphaDiscriminantRowTable.r25.form),(23,AlphaDiscriminantRowTable.r26.form)]
theorem wb16_scan_active12 : scanOk active12 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active12 : valid rows active12 wb16 = true := (scan_valid_pairs rows active12 wb16 wb16q wb16_scan_active12).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows active12 wb16 wb16q wb16_scan_active12).2
theorem wb16_scan_active13 : scanOk active13 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active13 : valid rows active13 wb16 = true := (scan_valid_pairs rows active13 wb16 wb16q wb16_scan_active13).1
theorem wb16_scan_active14 : scanOk active14 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active14 : valid rows active14 wb16 = true := (scan_valid_pairs rows active14 wb16 wb16q wb16_scan_active14).1
theorem wb16_scan_active15 : scanOk active15 rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_active15 : valid rows active15 wb16 = true := (scan_valid_pairs rows active15 wb16 wb16q wb16_scan_active15).1
def wb17 : Weights := [(2,40580),(4,4922),(5,23),(6,mw0),(7,6171),(8,424),(9,424),(10,530),(11,1908)]
def wb17q : List (ℤ × Form) := [(40580,AlphaDiscriminantRowTable.r2.form),(4922,AlphaDiscriminantRowTable.r4.form),(23,AlphaDiscriminantRowTable.r5.form),(mw0,AlphaDiscriminantRowTable.r6.form),(6171,AlphaDiscriminantRowTable.r7.form),(424,AlphaDiscriminantRowTable.r8.form),(424,AlphaDiscriminantRowTable.r9.form),(530,AlphaDiscriminantRowTable.r10.form),(1908,AlphaDiscriminantRowTable.r11.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(12,530),(13,-424),(15,106),(16,106),(17,424),(18,212),(23,212)]
def wb18q : List (ℤ × Form) := [(530,AlphaDiscriminantRowTable.r12.form),(-424,AlphaDiscriminantRowTable.r13.form),(106,AlphaDiscriminantRowTable.r15.form),(106,AlphaDiscriminantRowTable.r16.form),(424,AlphaDiscriminantRowTable.r17.form),(212,AlphaDiscriminantRowTable.r18.form),(212,AlphaDiscriminantRowTable.r23.form)]
theorem wb18_scan_active13 : scanOk active13 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active13 : valid rows active13 wb18 = true := (scan_valid_pairs rows active13 wb18 wb18q wb18_scan_active13).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows active13 wb18 wb18q wb18_scan_active13).2
theorem wb18_scan_active15 : scanOk active15 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active15 : valid rows active15 wb18 = true := (scan_valid_pairs rows active15 wb18 wb18q wb18_scan_active15).1
def wb19 : Weights := [(0,mw1),(1,mw2),(2,mw3),(3,mw4),(5,mw5),(6,mw6),(8,mw7),(9,mw7),(10,mw8),(11,mw8)]
def wb19q : List (ℤ × Form) := [(mw1,AlphaDiscriminantRowTable.r0.form),(mw2,AlphaDiscriminantRowTable.r1.form),(mw3,AlphaDiscriminantRowTable.r2.form),(mw4,AlphaDiscriminantRowTable.r3.form),(mw5,AlphaDiscriminantRowTable.r5.form),(mw6,AlphaDiscriminantRowTable.r6.form),(mw7,AlphaDiscriminantRowTable.r8.form),(mw7,AlphaDiscriminantRowTable.r9.form),(mw8,AlphaDiscriminantRowTable.r10.form),(mw8,AlphaDiscriminantRowTable.r11.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(14,mw7),(15,mw9),(16,mw9),(18,mw10),(20,mw8)]
def wb20q : List (ℤ × Form) := [(mw7,AlphaDiscriminantRowTable.r14.form),(mw9,AlphaDiscriminantRowTable.r15.form),(mw9,AlphaDiscriminantRowTable.r16.form),(mw10,AlphaDiscriminantRowTable.r18.form),(mw8,AlphaDiscriminantRowTable.r20.form)]
theorem wb20_scan_active16 : scanOk active16 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active16 : valid rows active16 wb20 = true := (scan_valid_pairs rows active16 wb20 wb20q wb20_scan_active16).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows active16 wb20 wb20q wb20_scan_active16).2
theorem wb20_scan_active17 : scanOk active17 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active17 : valid rows active17 wb20 = true := (scan_valid_pairs rows active17 wb20 wb20q wb20_scan_active17).1
theorem wb20_scan_active18 : scanOk active18 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active18 : valid rows active18 wb20 = true := (scan_valid_pairs rows active18 wb20 wb20q wb20_scan_active18).1
theorem wb20_scan_active19 : scanOk active19 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active19 : valid rows active19 wb20 = true := (scan_valid_pairs rows active19 wb20 wb20q wb20_scan_active19).1
def wb21 : Weights := [(27,38)]
def wb21q : List (ℤ × Form) := [(38,AlphaDiscriminantRowTable.r27.form)]
theorem wb21_scan_active16 : scanOk active16 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active16 : valid rows active16 wb21 = true := (scan_valid_pairs rows active16 wb21 wb21q wb21_scan_active16).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows active16 wb21 wb21q wb21_scan_active16).2
theorem wb21_scan_active17 : scanOk active17 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active17 : valid rows active17 wb21 = true := (scan_valid_pairs rows active17 wb21 wb21q wb21_scan_active17).1
theorem wb21_scan_active18 : scanOk active18 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active18 : valid rows active18 wb21 = true := (scan_valid_pairs rows active18 wb21 wb21q wb21_scan_active18).1
theorem wb21_scan_active19 : scanOk active19 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active19 : valid rows active19 wb21 = true := (scan_valid_pairs rows active19 wb21 wb21q wb21_scan_active19).1
def wb22 : Weights := [(0,20744967811103860),(1,2201511519043244),(2,1509803342695608),(3,mw11),(5,-13492385162566100),(6,16332887302053700),(8,mw12),(9,mw12),(11,mw13)]
def wb22q : List (ℤ × Form) := [(20744967811103860,AlphaDiscriminantRowTable.r0.form),(2201511519043244,AlphaDiscriminantRowTable.r1.form),(1509803342695608,AlphaDiscriminantRowTable.r2.form),(mw11,AlphaDiscriminantRowTable.r3.form),(-13492385162566100,AlphaDiscriminantRowTable.r5.form),(16332887302053700,AlphaDiscriminantRowTable.r6.form),(mw12,AlphaDiscriminantRowTable.r8.form),(mw12,AlphaDiscriminantRowTable.r9.form),(mw13,AlphaDiscriminantRowTable.r11.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(12,mw14),(14,mw12),(15,mw10),(16,mw10),(18,mw7),(21,mw14)]
def wb23q : List (ℤ × Form) := [(mw14,AlphaDiscriminantRowTable.r12.form),(mw12,AlphaDiscriminantRowTable.r14.form),(mw10,AlphaDiscriminantRowTable.r15.form),(mw10,AlphaDiscriminantRowTable.r16.form),(mw7,AlphaDiscriminantRowTable.r18.form),(mw14,AlphaDiscriminantRowTable.r21.form)]
theorem wb23_scan_active20 : scanOk active20 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active20 : valid rows active20 wb23 = true := (scan_valid_pairs rows active20 wb23 wb23q wb23_scan_active20).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows active20 wb23 wb23q wb23_scan_active20).2
theorem wb23_scan_active21 : scanOk active21 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active21 : valid rows active21 wb23 = true := (scan_valid_pairs rows active21 wb23 wb23q wb23_scan_active21).1
def wb24 : Weights := [(25,2662970755769625),(27,76)]
def wb24q : List (ℤ × Form) := [(2662970755769625,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r27.form)]
theorem wb24_scan_active20 : scanOk active20 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active20 : valid rows active20 wb24 = true := (scan_valid_pairs rows active20 wb24 wb24q wb24_scan_active20).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows active20 wb24 wb24q wb24_scan_active20).2
theorem wb24_scan_active21 : scanOk active21 rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_active21 : valid rows active21 wb24 = true := (scan_valid_pairs rows active21 wb24 wb24q wb24_scan_active21).1
def wb25 : Weights := [(24,mw14),(25,mw13),(27,124)]
def wb25q : List (ℤ × Form) := [(mw14,AlphaDiscriminantRowTable.r24.form),(mw13,AlphaDiscriminantRowTable.r25.form),(124,AlphaDiscriminantRowTable.r27.form)]
theorem wb25_scan_active22 : scanOk active22 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active22 : valid rows active22 wb25 = true := (scan_valid_pairs rows active22 wb25 wb25q wb25_scan_active22).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows active22 wb25 wb25q wb25_scan_active22).2
theorem wb25_scan_active23 : scanOk active23 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active23 : valid rows active23 wb25 = true := (scan_valid_pairs rows active23 wb25 wb25q wb25_scan_active23).1
def wb26 : Weights := [(0,mw18),(1,mw19),(2,mw20),(3,61352642474),(5,mw21),(6,mw22),(8,mw23),(9,mw23),(10,mw24),(11,mw24)]
def wb26q : List (ℤ × Form) := [(mw18,AlphaDiscriminantRowTable.r0.form),(mw19,AlphaDiscriminantRowTable.r1.form),(mw20,AlphaDiscriminantRowTable.r2.form),(61352642474,AlphaDiscriminantRowTable.r3.form),(mw21,AlphaDiscriminantRowTable.r5.form),(mw22,AlphaDiscriminantRowTable.r6.form),(mw23,AlphaDiscriminantRowTable.r8.form),(mw23,AlphaDiscriminantRowTable.r9.form),(mw24,AlphaDiscriminantRowTable.r10.form),(mw24,AlphaDiscriminantRowTable.r11.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(14,mw23),(15,mw25),(16,mw25),(18,mw26),(20,mw24)]
def wb27q : List (ℤ × Form) := [(mw23,AlphaDiscriminantRowTable.r14.form),(mw25,AlphaDiscriminantRowTable.r15.form),(mw25,AlphaDiscriminantRowTable.r16.form),(mw26,AlphaDiscriminantRowTable.r18.form),(mw24,AlphaDiscriminantRowTable.r20.form)]
theorem wb27_scan_active24 : scanOk active24 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active24 : valid rows active24 wb27 = true := (scan_valid_pairs rows active24 wb27 wb27q wb27_scan_active24).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows active24 wb27 wb27q wb27_scan_active24).2
theorem wb27_scan_active25 : scanOk active25 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active25 : valid rows active25 wb27 = true := (scan_valid_pairs rows active25 wb27 wb27q wb27_scan_active25).1
theorem wb27_scan_active26 : scanOk active26 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active26 : valid rows active26 wb27 = true := (scan_valid_pairs rows active26 wb27 wb27q wb27_scan_active26).1
theorem wb27_scan_active27 : scanOk active27 rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_active27 : valid rows active27 wb27 = true := (scan_valid_pairs rows active27 wb27 wb27q wb27_scan_active27).1
def wb28 : Weights := [(28,38)]
def wb28q : List (ℤ × Form) := [(38,AlphaDiscriminantRowTable.r28.form)]
theorem wb28_scan_active24 : scanOk active24 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active24 : valid rows active24 wb28 = true := (scan_valid_pairs rows active24 wb28 wb28q wb28_scan_active24).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows active24 wb28 wb28q wb28_scan_active24).2
theorem wb28_scan_active25 : scanOk active25 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active25 : valid rows active25 wb28 = true := (scan_valid_pairs rows active25 wb28 wb28q wb28_scan_active25).1
theorem wb28_scan_active26 : scanOk active26 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active26 : valid rows active26 wb28 = true := (scan_valid_pairs rows active26 wb28 wb28q wb28_scan_active26).1
theorem wb28_scan_active27 : scanOk active27 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active27 : valid rows active27 wb28 = true := (scan_valid_pairs rows active27 wb28 wb28q wb28_scan_active27).1
def wb29 : Weights := [(0,5186298782041056),(1,550440704684256),(2,378593731083032),(3,122705284948),(5,-3373091928096308),(6,4083216544537636),(8,mw27),(9,mw27),(11,mw28)]
def wb29q : List (ℤ × Form) := [(5186298782041056,AlphaDiscriminantRowTable.r0.form),(550440704684256,AlphaDiscriminantRowTable.r1.form),(378593731083032,AlphaDiscriminantRowTable.r2.form),(122705284948,AlphaDiscriminantRowTable.r3.form),(-3373091928096308,AlphaDiscriminantRowTable.r5.form),(4083216544537636,AlphaDiscriminantRowTable.r6.form),(mw27,AlphaDiscriminantRowTable.r8.form),(mw27,AlphaDiscriminantRowTable.r9.form),(mw28,AlphaDiscriminantRowTable.r11.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(12,mw29),(14,mw27),(15,mw26),(16,mw26),(18,mw23),(21,mw29)]
def wb30q : List (ℤ × Form) := [(mw29,AlphaDiscriminantRowTable.r12.form),(mw27,AlphaDiscriminantRowTable.r14.form),(mw26,AlphaDiscriminantRowTable.r15.form),(mw26,AlphaDiscriminantRowTable.r16.form),(mw23,AlphaDiscriminantRowTable.r18.form),(mw29,AlphaDiscriminantRowTable.r21.form)]
theorem wb30_scan_active28 : scanOk active28 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active28 : valid rows active28 wb30 = true := (scan_valid_pairs rows active28 wb30 wb30q wb30_scan_active28).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows active28 wb30 wb30q wb30_scan_active28).2
theorem wb30_scan_active29 : scanOk active29 rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_active29 : valid rows active29 wb30 = true := (scan_valid_pairs rows active29 wb30 wb30q wb30_scan_active29).1
def wb31 : Weights := [(25,665741827913745),(28,76)]
def wb31q : List (ℤ × Form) := [(665741827913745,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r28.form)]
theorem wb31_scan_active28 : scanOk active28 rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_active28 : valid rows active28 wb31 = true := (scan_valid_pairs rows active28 wb31 wb31q wb31_scan_active28).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows active28 wb31 wb31q wb31_scan_active28).2
theorem wb31_scan_active29 : scanOk active29 rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_active29 : valid rows active29 wb31 = true := (scan_valid_pairs rows active29 wb31 wb31q wb31_scan_active29).1
def wb32 : Weights := [(24,mw29),(25,mw28),(28,124)]
def wb32q : List (ℤ × Form) := [(mw29,AlphaDiscriminantRowTable.r24.form),(mw28,AlphaDiscriminantRowTable.r25.form),(124,AlphaDiscriminantRowTable.r28.form)]
theorem wb32_scan_active30 : scanOk active30 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active30 : valid rows active30 wb32 = true := (scan_valid_pairs rows active30 wb32 wb32q wb32_scan_active30).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows active30 wb32 wb32q wb32_scan_active30).2
theorem wb32_scan_active31 : scanOk active31 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active31 : valid rows active31 wb32 = true := (scan_valid_pairs rows active31 wb32 wb32q wb32_scan_active31).1
def wb33 : Weights := [(0,mw32),(1,mw33),(2,mw34),(3,mw11),(5,mw35),(6,mw36),(8,mw37),(9,mw37),(10,mw38),(11,mw38)]
def wb33q : List (ℤ × Form) := [(mw32,AlphaDiscriminantRowTable.r0.form),(mw33,AlphaDiscriminantRowTable.r1.form),(mw34,AlphaDiscriminantRowTable.r2.form),(mw11,AlphaDiscriminantRowTable.r3.form),(mw35,AlphaDiscriminantRowTable.r5.form),(mw36,AlphaDiscriminantRowTable.r6.form),(mw37,AlphaDiscriminantRowTable.r8.form),(mw37,AlphaDiscriminantRowTable.r9.form),(mw38,AlphaDiscriminantRowTable.r10.form),(mw38,AlphaDiscriminantRowTable.r11.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(14,mw37),(15,mw39),(16,mw39),(18,mw40),(20,mw38)]
def wb34q : List (ℤ × Form) := [(mw37,AlphaDiscriminantRowTable.r14.form),(mw39,AlphaDiscriminantRowTable.r15.form),(mw39,AlphaDiscriminantRowTable.r16.form),(mw40,AlphaDiscriminantRowTable.r18.form),(mw38,AlphaDiscriminantRowTable.r20.form)]
theorem wb34_scan_active32 : scanOk active32 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active32 : valid rows active32 wb34 = true := (scan_valid_pairs rows active32 wb34 wb34q wb34_scan_active32).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows active32 wb34 wb34q wb34_scan_active32).2
theorem wb34_scan_active33 : scanOk active33 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active33 : valid rows active33 wb34 = true := (scan_valid_pairs rows active33 wb34 wb34q wb34_scan_active33).1
theorem wb34_scan_active34 : scanOk active34 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active34 : valid rows active34 wb34 = true := (scan_valid_pairs rows active34 wb34 wb34q wb34_scan_active34).1
theorem wb34_scan_active35 : scanOk active35 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active35 : valid rows active35 wb34 = true := (scan_valid_pairs rows active35 wb34 wb34q wb34_scan_active35).1
def wb35 : Weights := [(29,38)]
def wb35q : List (ℤ × Form) := [(38,AlphaDiscriminantRowTable.r29.form)]
theorem wb35_scan_active32 : scanOk active32 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active32 : valid rows active32 wb35 = true := (scan_valid_pairs rows active32 wb35 wb35q wb35_scan_active32).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows active32 wb35 wb35q wb35_scan_active32).2
theorem wb35_scan_active33 : scanOk active33 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active33 : valid rows active33 wb35 = true := (scan_valid_pairs rows active33 wb35 wb35q wb35_scan_active33).1
theorem wb35_scan_active34 : scanOk active34 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active34 : valid rows active34 wb35 = true := (scan_valid_pairs rows active34 wb35 wb35q wb35_scan_active34).1
theorem wb35_scan_active35 : scanOk active35 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active35 : valid rows active35 wb35 = true := (scan_valid_pairs rows active35 wb35 wb35q wb35_scan_active35).1
def wb36 : Weights := [(0,41489935356570660),(1,4403023009901244),(2,3019606666055704),(3,473349472736),(5,-26984770152358132),(6,32665774394959844),(8,mw41),(9,mw41),(11,mw42)]
def wb36q : List (ℤ × Form) := [(41489935356570660,AlphaDiscriminantRowTable.r0.form),(4403023009901244,AlphaDiscriminantRowTable.r1.form),(3019606666055704,AlphaDiscriminantRowTable.r2.form),(473349472736,AlphaDiscriminantRowTable.r3.form),(-26984770152358132,AlphaDiscriminantRowTable.r5.form),(32665774394959844,AlphaDiscriminantRowTable.r6.form),(mw41,AlphaDiscriminantRowTable.r8.form),(mw41,AlphaDiscriminantRowTable.r9.form),(mw42,AlphaDiscriminantRowTable.r11.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(12,mw43),(14,mw41),(15,mw40),(16,mw40),(18,mw37),(21,mw43)]
def wb37q : List (ℤ × Form) := [(mw43,AlphaDiscriminantRowTable.r12.form),(mw41,AlphaDiscriminantRowTable.r14.form),(mw40,AlphaDiscriminantRowTable.r15.form),(mw40,AlphaDiscriminantRowTable.r16.form),(mw37,AlphaDiscriminantRowTable.r18.form),(mw43,AlphaDiscriminantRowTable.r21.form)]
theorem wb37_scan_active36 : scanOk active36 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active36 : valid rows active36 wb37 = true := (scan_valid_pairs rows active36 wb37 wb37q wb37_scan_active36).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows active36 wb37 wb37q wb37_scan_active36).2
theorem wb37_scan_active37 : scanOk active37 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active37 : valid rows active37 wb37 = true := (scan_valid_pairs rows active37 wb37 wb37q wb37_scan_active37).1
def wb38 : Weights := [(25,5325941477439105),(29,76)]
def wb38q : List (ℤ × Form) := [(5325941477439105,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r29.form)]
theorem wb38_scan_active36 : scanOk active36 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active36 : valid rows active36 wb38 = true := (scan_valid_pairs rows active36 wb38 wb38q wb38_scan_active36).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows active36 wb38 wb38q wb38_scan_active36).2
theorem wb38_scan_active37 : scanOk active37 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active37 : valid rows active37 wb38 = true := (scan_valid_pairs rows active37 wb38 wb38q wb38_scan_active37).1
def wb39 : Weights := [(24,mw43),(25,mw42),(29,124)]
def wb39q : List (ℤ × Form) := [(mw43,AlphaDiscriminantRowTable.r24.form),(mw42,AlphaDiscriminantRowTable.r25.form),(124,AlphaDiscriminantRowTable.r29.form)]
theorem wb39_scan_active38 : scanOk active38 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active38 : valid rows active38 wb39 = true := (scan_valid_pairs rows active38 wb39 wb39q wb39_scan_active38).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows active38 wb39 wb39q wb39_scan_active38).2
theorem wb39_scan_active39 : scanOk active39 rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_active39 : valid rows active39 wb39 = true := (scan_valid_pairs rows active39 wb39 wb39q wb39_scan_active39).1
def wb40 : Weights := [(0,mw47),(1,mw48),(2,mw49),(3,mw50),(5,mw51),(6,mw52),(8,mw53),(9,mw53),(10,mw54),(11,mw54)]
def wb40q : List (ℤ × Form) := [(mw47,AlphaDiscriminantRowTable.r0.form),(mw48,AlphaDiscriminantRowTable.r1.form),(mw49,AlphaDiscriminantRowTable.r2.form),(mw50,AlphaDiscriminantRowTable.r3.form),(mw51,AlphaDiscriminantRowTable.r5.form),(mw52,AlphaDiscriminantRowTable.r6.form),(mw53,AlphaDiscriminantRowTable.r8.form),(mw53,AlphaDiscriminantRowTable.r9.form),(mw54,AlphaDiscriminantRowTable.r10.form),(mw54,AlphaDiscriminantRowTable.r11.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(14,mw53),(15,mw55),(16,mw55),(18,mw56),(20,mw54)]
def wb41q : List (ℤ × Form) := [(mw53,AlphaDiscriminantRowTable.r14.form),(mw55,AlphaDiscriminantRowTable.r15.form),(mw55,AlphaDiscriminantRowTable.r16.form),(mw56,AlphaDiscriminantRowTable.r18.form),(mw54,AlphaDiscriminantRowTable.r20.form)]
theorem wb41_scan_active40 : scanOk active40 rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_active40 : valid rows active40 wb41 = true := (scan_valid_pairs rows active40 wb41 wb41q wb41_scan_active40).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows active40 wb41 wb41q wb41_scan_active40).2
theorem wb41_scan_active41 : scanOk active41 rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_active41 : valid rows active41 wb41 = true := (scan_valid_pairs rows active41 wb41 wb41q wb41_scan_active41).1
theorem wb41_scan_active42 : scanOk active42 rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_active42 : valid rows active42 wb41 = true := (scan_valid_pairs rows active42 wb41 wb41q wb41_scan_active42).1
theorem wb41_scan_active43 : scanOk active43 rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_active43 : valid rows active43 wb41 = true := (scan_valid_pairs rows active43 wb41 wb41q wb41_scan_active43).1
def wb42 : Weights := [(30,38)]
def wb42q : List (ℤ × Form) := [(38,AlphaDiscriminantRowTable.r30.form)]
theorem wb42_scan_active40 : scanOk active40 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active40 : valid rows active40 wb42 = true := (scan_valid_pairs rows active40 wb42 wb42q wb42_scan_active40).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows active40 wb42 wb42q wb42_scan_active40).2
theorem wb42_scan_active41 : scanOk active41 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active41 : valid rows active41 wb42 = true := (scan_valid_pairs rows active41 wb42 wb42q wb42_scan_active41).1
theorem wb42_scan_active42 : scanOk active42 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active42 : valid rows active42 wb42 = true := (scan_valid_pairs rows active42 wb42 wb42q wb42_scan_active42).1
theorem wb42_scan_active43 : scanOk active43 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active43 : valid rows active43 wb42 = true := (scan_valid_pairs rows active43 wb42 wb42q wb42_scan_active43).1
def wb43 : Weights := [(0,41490389990691388),(1,4403525609288804),(2,3028749829328744),(3,981642279584),(5,-26984735251996396),(6,32665732147153532),(8,mw57),(9,mw57),(11,mw58)]
def wb43q : List (ℤ × Form) := [(41490389990691388,AlphaDiscriminantRowTable.r0.form),(4403525609288804,AlphaDiscriminantRowTable.r1.form),(3028749829328744,AlphaDiscriminantRowTable.r2.form),(981642279584,AlphaDiscriminantRowTable.r3.form),(-26984735251996396,AlphaDiscriminantRowTable.r5.form),(32665732147153532,AlphaDiscriminantRowTable.r6.form),(mw57,AlphaDiscriminantRowTable.r8.form),(mw57,AlphaDiscriminantRowTable.r9.form),(mw58,AlphaDiscriminantRowTable.r11.form)]
theorem wb43_scan_common : scanOk common rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_common : valid rows common wb43 = true := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).1
theorem wb43q_eq : pairs rows wb43 = wb43q := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).2
def wb44 : Weights := [(12,mw59),(14,mw57),(15,mw56),(16,mw56),(18,mw53),(21,mw59)]
def wb44q : List (ℤ × Form) := [(mw59,AlphaDiscriminantRowTable.r12.form),(mw57,AlphaDiscriminantRowTable.r14.form),(mw56,AlphaDiscriminantRowTable.r15.form),(mw56,AlphaDiscriminantRowTable.r16.form),(mw53,AlphaDiscriminantRowTable.r18.form),(mw59,AlphaDiscriminantRowTable.r21.form)]
theorem wb44_scan_active44 : scanOk active44 rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_active44 : valid rows active44 wb44 = true := (scan_valid_pairs rows active44 wb44 wb44q wb44_scan_active44).1
theorem wb44q_eq : pairs rows wb44 = wb44q := (scan_valid_pairs rows active44 wb44 wb44q wb44_scan_active44).2
theorem wb44_scan_active45 : scanOk active45 rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_active45 : valid rows active45 wb44 = true := (scan_valid_pairs rows active45 wb44 wb44q wb44_scan_active45).1
def wb45 : Weights := [(25,5325934589209815),(30,76)]
def wb45q : List (ℤ × Form) := [(5325934589209815,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r30.form)]
theorem wb45_scan_active44 : scanOk active44 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active44 : valid rows active44 wb45 = true := (scan_valid_pairs rows active44 wb45 wb45q wb45_scan_active44).1
theorem wb45q_eq : pairs rows wb45 = wb45q := (scan_valid_pairs rows active44 wb45 wb45q wb45_scan_active44).2
theorem wb45_scan_active45 : scanOk active45 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active45 : valid rows active45 wb45 = true := (scan_valid_pairs rows active45 wb45 wb45q wb45_scan_active45).1
def wb46 : Weights := [(24,mw59),(25,mw58),(30,124)]
def wb46q : List (ℤ × Form) := [(mw59,AlphaDiscriminantRowTable.r24.form),(mw58,AlphaDiscriminantRowTable.r25.form),(124,AlphaDiscriminantRowTable.r30.form)]
theorem wb46_scan_active46 : scanOk active46 rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_active46 : valid rows active46 wb46 = true := (scan_valid_pairs rows active46 wb46 wb46q wb46_scan_active46).1
theorem wb46q_eq : pairs rows wb46 = wb46q := (scan_valid_pairs rows active46 wb46 wb46q wb46_scan_active46).2
theorem wb46_scan_active47 : scanOk active47 rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_active47 : valid rows active47 wb46 = true := (scan_valid_pairs rows active47 wb46 wb46q wb46_scan_active47).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    6922852490 x hx h (by decide)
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
    6922852490 x hx h (by decide)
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
    6922852490 x hx h (by decide)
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
    6922852490 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active3⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (wb4 ++ (wb5 ++ (wb6)))
    (wb4q ++ (wb5q ++ (wb6q)))
    6922851955 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active4, wb6_valid_active4⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq, wb6q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active5 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (wb7 ++ (wb8 ++ (wb6)))
    (wb7q ++ (wb8q ++ (wb6q)))
    6922851955 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active5, wb6_valid_active5⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb6q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (wb4 ++ (wb5 ++ (wb6)))
    (wb4q ++ (wb5q ++ (wb6q)))
    6922851955 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active6, wb6_valid_active6⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq, wb6q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active7 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (wb7 ++ (wb8 ++ (wb6)))
    (wb7q ++ (wb8q ++ (wb6q)))
    6922851955 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active7, wb6_valid_active7⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb6q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active8 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (wb9 ++ (wb10 ++ (wb11)))
    (wb9q ++ (wb10q ++ (wb11q)))
    6923354386 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb9 wb9_valid_common, wb10_valid_active8, wb11_valid_active8⟩)
    (by simp only [pairs_append, wb9q_eq, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active9 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (wb12 ++ (wb13 ++ (wb11)))
    (wb12q ++ (wb13q ++ (wb11q)))
    6923354386 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active9, wb11_valid_active9⟩)
    (by simp only [pairs_append, wb12q_eq, wb13q_eq, wb11q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active10 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (wb9 ++ (wb10 ++ (wb11)))
    (wb9q ++ (wb10q ++ (wb11q)))
    6923354386 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb9 wb9_valid_common, wb10_valid_active10, wb11_valid_active10⟩)
    (by simp only [pairs_append, wb9q_eq, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active11 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (wb12 ++ (wb13 ++ (wb11)))
    (wb12q ++ (wb13q ++ (wb11q)))
    6923354386 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active11, wb11_valid_active11⟩)
    (by simp only [pairs_append, wb12q_eq, wb13q_eq, wb11q_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active12 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (wb14 ++ (wb15 ++ (wb16)))
    (wb14q ++ (wb15q ++ (wb16q)))
    6923353856 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, wb15_valid_active12, wb16_valid_active12⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq, wb16q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active13 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (wb17 ++ (wb18 ++ (wb16)))
    (wb17q ++ (wb18q ++ (wb16q)))
    6923353856 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb17 wb17_valid_common, wb18_valid_active13, wb16_valid_active13⟩)
    (by simp only [pairs_append, wb17q_eq, wb18q_eq, wb16q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active14 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (wb14 ++ (wb15 ++ (wb16)))
    (wb14q ++ (wb15q ++ (wb16q)))
    6923353856 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, wb15_valid_active14, wb16_valid_active14⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq, wb16q_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active15 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (wb17 ++ (wb18 ++ (wb16)))
    (wb17q ++ (wb18q ++ (wb16q)))
    6923353856 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb17 wb17_valid_common, wb18_valid_active15, wb16_valid_active15⟩)
    (by simp only [pairs_append, wb17q_eq, wb18q_eq, wb16q_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active16 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    42520842838727314553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active16, wb21_valid_active16⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active17 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    42520842838727314553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active17, wb21_valid_active17⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active18 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    42520842838727314553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active18, wb21_valid_active18⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active19 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    42520842838727314553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active19, wb21_valid_active19⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active20 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    85039910363617449356 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active20, wb24_valid_active20⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active21 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (wb22 ++ (wb23 ++ (wb24)))
    (wb22q ++ (wb23q ++ (wb24q)))
    85039910363617449356 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb23_valid_active21, wb24_valid_active21⟩)
    (by simp only [pairs_append, wb22q_eq, wb23q_eq, wb24q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,33865740258508190),(1,3610627360935606),(2,594611941050992),(3,386153517232),(5,-22013891581028900),(6,26629707557696250),(8,mw15),(11,6036067046411150)]
private def b0wq : List (ℤ × Form) := [(33865740258508190,AlphaDiscriminantRowTable.r0.form),(3610627360935606,AlphaDiscriminantRowTable.r1.form),(594611941050992,AlphaDiscriminantRowTable.r2.form),(386153517232,AlphaDiscriminantRowTable.r3.form),(-22013891581028900,AlphaDiscriminantRowTable.r5.form),(26629707557696250,AlphaDiscriminantRowTable.r6.form),(mw15,AlphaDiscriminantRowTable.r8.form),(6036067046411150,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(12,2840502139487600),(13,-2130376604615700),(15,mw16),(16,mw16),(17,mw10),(18,mw17),(22,mw15)]
private def b1wq : List (ℤ × Form) := [(2840502139487600,AlphaDiscriminantRowTable.r12.form),(-2130376604615700,AlphaDiscriminantRowTable.r13.form),(mw16,AlphaDiscriminantRowTable.r15.form),(mw16,AlphaDiscriminantRowTable.r16.form),(mw10,AlphaDiscriminantRowTable.r17.form),(mw17,AlphaDiscriminantRowTable.r18.form),(mw15,AlphaDiscriminantRowTable.r22.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w ++ (wb25)))
    (b0wq ++ (b1wq ++ (wb25q)))
    21177514723151206169 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22, wb25_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb25q_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,33865740258508190),(1,3610627360935606),(2,594611941050992),(3,386153517232),(5,-22013891581028900),(6,26629707557696250),(8,mw15),(9,mw15),(11,6036067046411150)]
private def b0wq : List (ℤ × Form) := [(33865740258508190,AlphaDiscriminantRowTable.r0.form),(3610627360935606,AlphaDiscriminantRowTable.r1.form),(594611941050992,AlphaDiscriminantRowTable.r2.form),(386153517232,AlphaDiscriminantRowTable.r3.form),(-22013891581028900,AlphaDiscriminantRowTable.r5.form),(26629707557696250,AlphaDiscriminantRowTable.r6.form),(mw15,AlphaDiscriminantRowTable.r8.form),(mw15,AlphaDiscriminantRowTable.r9.form),(6036067046411150,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active23 : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active23 : valid rows active23 b0w = true := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).2
private def b1w : Weights := [(12,mw8),(13,-2130376604615700),(15,mw16),(16,mw16),(17,mw10),(18,mw17),(23,mw17)]
private def b1wq : List (ℤ × Form) := [(mw8,AlphaDiscriminantRowTable.r12.form),(-2130376604615700,AlphaDiscriminantRowTable.r13.form),(mw16,AlphaDiscriminantRowTable.r15.form),(mw16,AlphaDiscriminantRowTable.r16.form),(mw10,AlphaDiscriminantRowTable.r17.form),(mw17,AlphaDiscriminantRowTable.r18.form),(mw17,AlphaDiscriminantRowTable.r23.form)]
private theorem b1w_scan_active23 : scanOk active23 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active23 : valid rows active23 b1w = true := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (b0w ++ (b1w ++ (wb25)))
    (b0wq ++ (b1wq ++ (wb25q)))
    21177514723151206169 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active23, b1w_valid_active23, wb25_valid_active23⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb25q_eq])
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active24 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 (wb26 ++ (wb27 ++ (wb28)))
    (wb26q ++ (wb27q ++ (wb28q)))
    10715682389327197557 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb26 wb26_valid_common, wb27_valid_active24, wb28_valid_active24⟩)
    (by simp only [pairs_append, wb26q_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active25 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 (wb26 ++ (wb27 ++ (wb28)))
    (wb26q ++ (wb27q ++ (wb28q)))
    10715682389327197557 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb26 wb26_valid_common, wb27_valid_active25, wb28_valid_active25⟩)
    (by simp only [pairs_append, wb26q_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active26 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 (wb26 ++ (wb27 ++ (wb28)))
    (wb26q ++ (wb27q ++ (wb28q)))
    10715682389327197557 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb26 wb26_valid_common, wb27_valid_active26, wb28_valid_active26⟩)
    (by simp only [pairs_append, wb26q_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active27 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 (wb26 ++ (wb27 ++ (wb28)))
    (wb26q ++ (wb27q ++ (wb28q)))
    10715682389327197557 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb26 wb26_valid_common, wb27_valid_active27, wb28_valid_active27⟩)
    (by simp only [pairs_append, wb26q_eq, wb27q_eq, wb28q_eq])
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active28 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 (wb29 ++ (wb30 ++ (wb31)))
    (wb29q ++ (wb30q ++ (wb31q)))
    21430920950769119284 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, wb30_valid_active28, wb31_valid_active28⟩)
    (by simp only [pairs_append, wb29q_eq, wb30q_eq, wb31q_eq])
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active29 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 (wb29 ++ (wb30 ++ (wb31)))
    (wb29q ++ (wb30q ++ (wb31q)))
    21430920950769119284 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, wb30_valid_active29, wb31_valid_active29⟩)
    (by simp only [pairs_append, wb29q_eq, wb30q_eq, wb31q_eq])
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,8466527780017258),(1,902759338014058),(2,150518313581968),(3,200203359652),(5,-5503465777420292),(6,6657418279137450),(8,mw30),(11,1509014809937822)]
private def b0wq : List (ℤ × Form) := [(8466527780017258,AlphaDiscriminantRowTable.r0.form),(902759338014058,AlphaDiscriminantRowTable.r1.form),(150518313581968,AlphaDiscriminantRowTable.r2.form),(200203359652,AlphaDiscriminantRowTable.r3.form),(-5503465777420292,AlphaDiscriminantRowTable.r5.form),(6657418279137450,AlphaDiscriminantRowTable.r6.form),(mw30,AlphaDiscriminantRowTable.r8.form),(1509014809937822,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active30 : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active30 : valid rows active30 b0w = true := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).2
private def b1w : Weights := [(12,710124616441328),(13,-532593462330996),(15,mw31),(16,mw31),(17,mw26),(18,266296731165498),(22,mw30)]
private def b1wq : List (ℤ × Form) := [(710124616441328,AlphaDiscriminantRowTable.r12.form),(-532593462330996,AlphaDiscriminantRowTable.r13.form),(mw31,AlphaDiscriminantRowTable.r15.form),(mw31,AlphaDiscriminantRowTable.r16.form),(mw26,AlphaDiscriminantRowTable.r17.form),(266296731165498,AlphaDiscriminantRowTable.r18.form),(mw30,AlphaDiscriminantRowTable.r22.form)]
private theorem b1w_scan_active30 : scanOk active30 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active30 : valid rows active30 b1w = true := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 (b0w ++ (b1w ++ (wb32)))
    (b0wq ++ (b1wq ++ (wb32q)))
    5573324282885701177 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active30, b1w_valid_active30, wb32_valid_active30⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb32q_eq])
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,8466527780017258),(1,902759338014058),(2,150518313581968),(3,200203359652),(5,-5503465777420292),(6,6657418279137450),(8,mw30),(9,mw30),(11,1509014809937822)]
private def b0wq : List (ℤ × Form) := [(8466527780017258,AlphaDiscriminantRowTable.r0.form),(902759338014058,AlphaDiscriminantRowTable.r1.form),(150518313581968,AlphaDiscriminantRowTable.r2.form),(200203359652,AlphaDiscriminantRowTable.r3.form),(-5503465777420292,AlphaDiscriminantRowTable.r5.form),(6657418279137450,AlphaDiscriminantRowTable.r6.form),(mw30,AlphaDiscriminantRowTable.r8.form),(mw30,AlphaDiscriminantRowTable.r9.form),(1509014809937822,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active31 : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active31 : valid rows active31 b0w = true := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).2
private def b1w : Weights := [(12,mw24),(13,-532593462330996),(15,mw31),(16,mw31),(17,mw26),(18,266296731165498),(23,266296731165498)]
private def b1wq : List (ℤ × Form) := [(mw24,AlphaDiscriminantRowTable.r12.form),(-532593462330996,AlphaDiscriminantRowTable.r13.form),(mw31,AlphaDiscriminantRowTable.r15.form),(mw31,AlphaDiscriminantRowTable.r16.form),(mw26,AlphaDiscriminantRowTable.r17.form),(266296731165498,AlphaDiscriminantRowTable.r18.form),(266296731165498,AlphaDiscriminantRowTable.r23.form)]
private theorem b1w_scan_active31 : scanOk active31 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active31 : valid rows active31 b1w = true := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 (b0w ++ (b1w ++ (wb32)))
    (b0wq ++ (b1wq ++ (wb32q)))
    5573324282885701177 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active31, b1w_valid_active31, wb32_valid_active31⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb32q_eq])
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active32 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    85041685120898049441 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active32, wb35_valid_active32⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active33 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    85041685120898049441 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active33, wb35_valid_active33⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active34 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    85041685120898049441 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active34, wb35_valid_active34⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active35 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    85041685120898049441 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active35, wb35_valid_active35⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active36 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    170079819614144472812 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active36, wb38_valid_active36⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active37 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    170079819614144472812 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active37, wb38_valid_active37⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,67731480083369246),(1,7221254675645462),(2,1189223874484496),(3,772307034464),(5,-44027782880163268),(6,53259414774391050),(8,mw44),(11,12072134015528638)]
private def b0wq : List (ℤ × Form) := [(67731480083369246,AlphaDiscriminantRowTable.r0.form),(7221254675645462,AlphaDiscriminantRowTable.r1.form),(1189223874484496,AlphaDiscriminantRowTable.r2.form),(772307034464,AlphaDiscriminantRowTable.r3.form),(-44027782880163268,AlphaDiscriminantRowTable.r5.form),(53259414774391050,AlphaDiscriminantRowTable.r6.form),(mw44,AlphaDiscriminantRowTable.r8.form),(12072134015528638,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active38 : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active38 : valid rows active38 b0w = true := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active38 b0w b0wq b0w_scan_active38).2
private def b1w : Weights := [(12,5681004242601712),(13,-4260753181951284),(15,mw45),(16,mw45),(17,mw40),(18,mw46),(22,mw44)]
private def b1wq : List (ℤ × Form) := [(5681004242601712,AlphaDiscriminantRowTable.r12.form),(-4260753181951284,AlphaDiscriminantRowTable.r13.form),(mw45,AlphaDiscriminantRowTable.r15.form),(mw45,AlphaDiscriminantRowTable.r16.form),(mw40,AlphaDiscriminantRowTable.r17.form),(mw46,AlphaDiscriminantRowTable.r18.form),(mw44,AlphaDiscriminantRowTable.r22.form)]
private theorem b1w_scan_active38 : scanOk active38 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active38 : valid rows active38 b1w = true := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active38 b1w b1wq b1w_scan_active38).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 (b0w ++ (b1w ++ (wb39)))
    (b0wq ++ (b1wq ++ (wb39q)))
    42355029135750086657 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active38, b1w_valid_active38, wb39_valid_active38⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb39q_eq])
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,67731480083369246),(1,7221254675645462),(2,1189223874484496),(3,772307034464),(5,-44027782880163268),(6,53259414774391050),(8,mw44),(9,mw44),(11,12072134015528638)]
private def b0wq : List (ℤ × Form) := [(67731480083369246,AlphaDiscriminantRowTable.r0.form),(7221254675645462,AlphaDiscriminantRowTable.r1.form),(1189223874484496,AlphaDiscriminantRowTable.r2.form),(772307034464,AlphaDiscriminantRowTable.r3.form),(-44027782880163268,AlphaDiscriminantRowTable.r5.form),(53259414774391050,AlphaDiscriminantRowTable.r6.form),(mw44,AlphaDiscriminantRowTable.r8.form),(mw44,AlphaDiscriminantRowTable.r9.form),(12072134015528638,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active39 : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active39 : valid rows active39 b0w = true := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active39 b0w b0wq b0w_scan_active39).2
private def b1w : Weights := [(12,mw38),(13,-4260753181951284),(15,mw45),(16,mw45),(17,mw40),(18,mw46),(23,mw46)]
private def b1wq : List (ℤ × Form) := [(mw38,AlphaDiscriminantRowTable.r12.form),(-4260753181951284,AlphaDiscriminantRowTable.r13.form),(mw45,AlphaDiscriminantRowTable.r15.form),(mw45,AlphaDiscriminantRowTable.r16.form),(mw40,AlphaDiscriminantRowTable.r17.form),(mw46,AlphaDiscriminantRowTable.r18.form),(mw46,AlphaDiscriminantRowTable.r23.form)]
private theorem b1w_scan_active39 : scanOk active39 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active39 : valid rows active39 b1w = true := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active39 b1w b1wq b1w_scan_active39).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 (b0w ++ (b1w ++ (wb39)))
    (b0wq ++ (b1wq ++ (wb39q)))
    42355029135750086657 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active39, b1w_valid_active39, wb39_valid_active39⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb39q_eq])
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active40 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 (wb40 ++ (wb41 ++ (wb42)))
    (wb40q ++ (wb41q ++ (wb42q)))
    85725458558061000791 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb40 wb40_valid_common, wb41_valid_active40, wb42_valid_active40⟩)
    (by simp only [pairs_append, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active41 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 (wb40 ++ (wb41 ++ (wb42)))
    (wb40q ++ (wb41q ++ (wb42q)))
    85725458558061000791 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb40 wb40_valid_common, wb41_valid_active41, wb42_valid_active41⟩)
    (by simp only [pairs_append, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active42 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 (wb40 ++ (wb41 ++ (wb42)))
    (wb40q ++ (wb41q ++ (wb42q)))
    85725458558061000791 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb40 wb40_valid_common, wb41_valid_active42, wb42_valid_active42⟩)
    (by simp only [pairs_append, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active43 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 (wb40 ++ (wb41 ++ (wb42)))
    (wb40q ++ (wb41q ++ (wb42q)))
    85725458558061000791 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb40 wb40_valid_common, wb41_valid_active43, wb42_valid_active43⟩)
    (by simp only [pairs_append, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active44 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 (wb43 ++ (wb44 ++ (wb45)))
    (wb43q ++ (wb44q ++ (wb45q)))
    171447366493062528372 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb43 wb43_valid_common, wb44_valid_active44, wb45_valid_active44⟩)
    (by simp only [pairs_append, wb43q_eq, wb44q_eq, wb45q_eq])
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active45 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 (wb43 ++ (wb44 ++ (wb45)))
    (wb43q ++ (wb44q ++ (wb45q)))
    171447366493062528372 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb43 wb43_valid_common, wb44_valid_active45, wb45_valid_active45⟩)
    (by simp only [pairs_append, wb43q_eq, wb44q_eq, wb45q_eq])
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,67732221806490930),(1,7222074657886714),(2,1204146501038256),(3,1601626877216),(5,-44027725937467804),(6,53259345892098150),(8,mw60),(11,12072118402208914)]
private def b0wq : List (ℤ × Form) := [(67732221806490930,AlphaDiscriminantRowTable.r0.form),(7222074657886714,AlphaDiscriminantRowTable.r1.form),(1204146501038256,AlphaDiscriminantRowTable.r2.form),(1601626877216,AlphaDiscriminantRowTable.r3.form),(-44027725937467804,AlphaDiscriminantRowTable.r5.form),(53259345892098150,AlphaDiscriminantRowTable.r6.form),(mw60,AlphaDiscriminantRowTable.r8.form),(12072118402208914,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active46 : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active46 : valid rows active46 b0w = true := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active46 b0w b0wq b0w_scan_active46).2
private def b1w : Weights := [(12,5680996895157136),(13,-4260747671367852),(15,mw61),(16,mw61),(17,mw56),(18,mw62),(22,mw60)]
private def b1wq : List (ℤ × Form) := [(5680996895157136,AlphaDiscriminantRowTable.r12.form),(-4260747671367852,AlphaDiscriminantRowTable.r13.form),(mw61,AlphaDiscriminantRowTable.r15.form),(mw61,AlphaDiscriminantRowTable.r16.form),(mw56,AlphaDiscriminantRowTable.r17.form),(mw62,AlphaDiscriminantRowTable.r18.form),(mw60,AlphaDiscriminantRowTable.r22.form)]
private theorem b1w_scan_active46 : scanOk active46 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active46 : valid rows active46 b1w = true := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active46 b1w b1wq b1w_scan_active46).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 (b0w ++ (b1w ++ (wb46)))
    (b0wq ++ (b1wq ++ (wb46q)))
    44586593952533283735 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active46, b1w_valid_active46, wb46_valid_active46⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb46q_eq])
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,67732221806490930),(1,7222074657886714),(2,1204146501038256),(3,1601626877216),(5,-44027725937467804),(6,53259345892098150),(8,mw60),(9,mw60),(11,12072118402208914)]
private def b0wq : List (ℤ × Form) := [(67732221806490930,AlphaDiscriminantRowTable.r0.form),(7222074657886714,AlphaDiscriminantRowTable.r1.form),(1204146501038256,AlphaDiscriminantRowTable.r2.form),(1601626877216,AlphaDiscriminantRowTable.r3.form),(-44027725937467804,AlphaDiscriminantRowTable.r5.form),(53259345892098150,AlphaDiscriminantRowTable.r6.form),(mw60,AlphaDiscriminantRowTable.r8.form),(mw60,AlphaDiscriminantRowTable.r9.form),(12072118402208914,AlphaDiscriminantRowTable.r11.form)]
private theorem b0w_scan_active47 : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active47 : valid rows active47 b0w = true := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active47 b0w b0wq b0w_scan_active47).2
private def b1w : Weights := [(12,mw54),(13,-4260747671367852),(15,mw61),(16,mw61),(17,mw56),(18,mw62),(23,mw62)]
private def b1wq : List (ℤ × Form) := [(mw54,AlphaDiscriminantRowTable.r12.form),(-4260747671367852,AlphaDiscriminantRowTable.r13.form),(mw61,AlphaDiscriminantRowTable.r15.form),(mw61,AlphaDiscriminantRowTable.r16.form),(mw56,AlphaDiscriminantRowTable.r17.form),(mw62,AlphaDiscriminantRowTable.r18.form),(mw62,AlphaDiscriminantRowTable.r23.form)]
private theorem b1w_scan_active47 : scanOk active47 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active47 : valid rows active47 b1w = true := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active47 b1w b1wq b1w_scan_active47).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 (b0w ++ (b1w ++ (wb46)))
    (b0wq ++ (b1wq ++ (wb46q)))
    44586593952533283735 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active47, b1w_valid_active47, wb46_valid_active47⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb46q_eq])
    (by decide +kernel)
end case47
end alphaDiscriminant
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaDiscriminant

-- merged module BetaKernelAlphaDiscriminantRows
section Merged_BetaKernelAlphaDiscriminantRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant
open AlphaDiscriminantRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaDiscriminant.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaDiscriminant.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaDiscriminant.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaDiscriminant.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaDiscriminant.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaDiscriminant.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaDiscriminant.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaDiscriminant.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaDiscriminant.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaDiscriminant.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaDiscriminant.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaDiscriminant.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaDiscriminant.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaDiscriminant.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 17)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaDiscriminant.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaDiscriminant.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 19)) ≤ ((x 15) + ((2 : ℚ) * (x 18))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaDiscriminant.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaDiscriminant.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 19)) + (x 15) + ((23 : ℚ) * (x 3)) + ((-20 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaDiscriminant.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaDiscriminant.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaDiscriminant.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaDiscriminant.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-(2 : ℚ))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaDiscriminant.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaDiscriminant.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaDiscriminant.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaDiscriminant.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminant.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminant.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminant.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminant.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaDiscriminant.Holds x 30 := by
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
  row18 : Predicate18 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate25 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate26 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate27 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate28 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate30 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaDiscriminant.Holds x i.val by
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
    · exact predicate18 x hx source.row18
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant

end Merged_BetaKernelAlphaDiscriminantRows
