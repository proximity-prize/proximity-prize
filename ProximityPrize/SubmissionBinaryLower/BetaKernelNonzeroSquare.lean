import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace NonzeroSquareRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r4 : Row := ⟨(n 5242874 z (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .le⟩
def r5 : Row := ⟨(n 1048561 (n 0 (n 0 z (n 0 z (n 524288 z z))) z) (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) (n 0 (n (-524288) z z) z)) z) z)), .le⟩
def r6 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r7 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r8 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))), .le⟩
def r11 : Row := ⟨(n 0 z (n 0 (n 1 z z) (n 0 (n 0 (n (-2097152) z z) z) z))), .eq⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 1 z z)) z), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-2097152) z z) z))) (n 0 z (n 1 z z))), .eq⟩
def r14 : Row := ⟨(n 0 (n 1 z z) (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .eq⟩
def r15 : Row := ⟨(n 5242874 (n (-1) z z) (n 1 z z)), .eq⟩
def r16 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r17 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r18 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-433774) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
def r20 : Row := ⟨(n 0 z (n (-1) (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 2 (n 0 z (n 0 (n 1 z z) z)) (n (-1) z z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2 z z) z))), .eq⟩
def r23 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1048576) z z))) z) (n 0 z (n 0 (n 1 z z) (n 0 z (n (-2097152) z z))))), .eq⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z (n 2097152 z z))) z) (n 0 (n 0 z (n 0 z (n (-2097152) z z))) z)), .eq⟩
def r25 : Row := ⟨(n 5 (n 0 z (n 0 z (n 2 z z))) (n (-2) (n 0 z (n 1 z z)) z)), .le⟩
def r26 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n (-3145728) z z))) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) z z) (n (-2) z z)))), .eq⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)) (n 0 z (n 0 (n 6291456 z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2097152 z z) z)) (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z))), .le⟩
def r28 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n 2097152 z z))) (n 0 (n 0 (n 1 z z) z) (n (-2) z z))) z), .eq⟩
def r29 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 2097152 (n (-4194304) z z) z) z)) (n 0 (n 0 (n (-1) (n (-2097152) z z) z) z) (n 0 (n 16777216 z z) z))) (n 0 (n 0 z (n 0 (n 8388608 z z) z)) (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z))), .le⟩
def r30 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n (-1) z z) (n (-1) z z)))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r32 : Row := ⟨(n (-1048575) (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r33 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n 361404866 (n (-1) (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r39 : Row := ⟨(n (-978644384432373122594) (n 177531383717975 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 0 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r40 : Row := ⟨(n (-244658530062681084636) (n 44382788527583 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 0 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r41 : Row := ⟨(n (-1957288756333226740818) (n 355062765162607 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 0 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r42 : Row := ⟨(n (-1957268227969929172718) (n 355062305947321 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 0 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end NonzeroSquareRowTable
namespace nonzeroSquare
open NonzeroSquareRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 33) || [33,34,35].contains i
def active1 (i : ℕ) : Bool := (i < 33) || [33,34,36].contains i
def active2 (i : ℕ) : Bool := (i < 33) || [33,35,37].contains i
def active3 (i : ℕ) : Bool := (i < 33) || [33,36,37].contains i
def active4 (i : ℕ) : Bool := (i < 33) || [34,35,38].contains i
def active5 (i : ℕ) : Bool := (i < 33) || [34,36,38].contains i
def active6 (i : ℕ) : Bool := (i < 33) || [35,37,38].contains i
def active7 (i : ℕ) : Bool := (i < 33) || [36,37,38].contains i
def active8 (i : ℕ) : Bool := (i < 33) || [34,35,39].contains i
def active9 (i : ℕ) : Bool := (i < 33) || [34,36,39].contains i
def active10 (i : ℕ) : Bool := (i < 33) || [35,37,39].contains i
def active11 (i : ℕ) : Bool := (i < 33) || [36,37,39].contains i
def active12 (i : ℕ) : Bool := (i < 33) || [34,35,40].contains i
def active13 (i : ℕ) : Bool := (i < 33) || [34,36,40].contains i
def active14 (i : ℕ) : Bool := (i < 33) || [35,37,40].contains i
def active15 (i : ℕ) : Bool := (i < 33) || [36,37,40].contains i
def active16 (i : ℕ) : Bool := (i < 33) || [34,35,41].contains i
def active17 (i : ℕ) : Bool := (i < 33) || [34,36,41].contains i
def active18 (i : ℕ) : Bool := (i < 33) || [35,37,41].contains i
def active19 (i : ℕ) : Bool := (i < 33) || [36,37,41].contains i
def active20 (i : ℕ) : Bool := (i < 33) || [34,35,42].contains i
def active21 (i : ℕ) : Bool := (i < 33) || [34,36,42].contains i
def active22 (i : ℕ) : Bool := (i < 33) || [35,37,42].contains i
def active23 (i : ℕ) : Bool := (i < 33) || [36,37,42].contains i
def active (branch : Fin 24) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23] branch
def Satisfies (branch : Fin 24) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 33
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 3313500160
def mw1 : ℤ := 7118968113396352862550
def mw2 : ℤ := 772996093997190505461
def mw3 : ℤ := 446772355712302448640
def mw4 : ℤ := 35506276743595
def mw5 : ℤ := 142025106974380
def mw6 : ℤ := 71012553487190
def mw7 : ℤ := 490845339209002747743
def mw8 : ℤ := 296624164376589160650
def mw9 : ℤ := 32205060759901523033
def mw10 : ℤ := 558464722357186461696
def mw11 : ℤ := 44382788527583
def mw12 : ℤ := 177531154110332
def mw13 : ℤ := 88765577055166
def mw14 : ℤ := 122703286521795212049
def mw15 : ℤ := 4745978711877548859450
def mw16 : ℤ := 515330726031419654099
def mw17 : ℤ := 4467723528517749571584
def mw18 : ℤ := 355062765162607
def mw19 : ℤ := 1420251060650428
def mw20 : ℤ := 710125530325214
def mw21 : ℤ := 981690672131865410511
def mw22 : ℤ := 14237959798916220564450
def mw23 : ℤ := 1545842906575151056959
def mw24 : ℤ := 4467717750252216778752
def mw25 : ℤ := 355062305947321
def mw26 : ℤ := 1420249223789284
def mw27 : ℤ := 710124611894642
def mw28 : ℤ := 981626285888221611417
def wb0 : Weights := [(4,107),(8,mw0)]
def wb0q : List (ℤ × Form) := [(107,NonzeroSquareRowTable.r4.form),(mw0,NonzeroSquareRowTable.r8.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(13,-1580),(14,-107),(15,-107),(16,-214),(18,214),(19,107)]
def wb1q : List (ℤ × Form) := [(-1580,NonzeroSquareRowTable.r13.form),(-107,NonzeroSquareRowTable.r14.form),(-107,NonzeroSquareRowTable.r15.form),(-214,NonzeroSquareRowTable.r16.form),(214,NonzeroSquareRowTable.r18.form),(107,NonzeroSquareRowTable.r19.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(33,1)]
def wb2q : List (ℤ × Form) := [(1,NonzeroSquareRowTable.r33.form)]
theorem wb2_scan_active0 : scanOk active0 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active0 : valid rows active0 wb2 = true := (scan_valid_pairs rows active0 wb2 wb2q wb2_scan_active0).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows active0 wb2 wb2q wb2_scan_active0).2
theorem wb2_scan_active1 : scanOk active1 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active1 : valid rows active1 wb2 = true := (scan_valid_pairs rows active1 wb2 wb2q wb2_scan_active1).1
theorem wb2_scan_active2 : scanOk active2 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active2 : valid rows active2 wb2 = true := (scan_valid_pairs rows active2 wb2 wb2q wb2_scan_active2).1
theorem wb2_scan_active3 : scanOk active3 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active3 : valid rows active3 wb2 = true := (scan_valid_pairs rows active3 wb2 wb2q wb2_scan_active3).1
def wb3 : Weights := [(4,106),(8,mw0)]
def wb3q : List (ℤ × Form) := [(106,NonzeroSquareRowTable.r4.form),(mw0,NonzeroSquareRowTable.r8.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(13,-1580),(14,-106),(15,-107),(16,-214),(18,214),(19,107)]
def wb4q : List (ℤ × Form) := [(-1580,NonzeroSquareRowTable.r13.form),(-106,NonzeroSquareRowTable.r14.form),(-107,NonzeroSquareRowTable.r15.form),(-214,NonzeroSquareRowTable.r16.form),(214,NonzeroSquareRowTable.r18.form),(107,NonzeroSquareRowTable.r19.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(38,1)]
def wb5q : List (ℤ × Form) := [(1,NonzeroSquareRowTable.r38.form)]
theorem wb5_scan_active4 : scanOk active4 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active4 : valid rows active4 wb5 = true := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active4 wb5 wb5q wb5_scan_active4).2
theorem wb5_scan_active5 : scanOk active5 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active5 : valid rows active5 wb5 = true := (scan_valid_pairs rows active5 wb5 wb5q wb5_scan_active5).1
theorem wb5_scan_active6 : scanOk active6 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active6 : valid rows active6 wb5 = true := (scan_valid_pairs rows active6 wb5 wb5q wb5_scan_active6).1
theorem wb5_scan_active7 : scanOk active7 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active7 : valid rows active7 wb5 = true := (scan_valid_pairs rows active7 wb5 wb5q wb5_scan_active7).1
def wb6 : Weights := [(0,893544711424604897280),(1,297848237141534965760),(2,mw3),(3,mw3),(6,1152715762424568872960),(7,129335592692792426496),(8,788753380065234911232),(9,74462059285383741440),(11,-975733029293620)]
def wb6q : List (ℤ × Form) := [(893544711424604897280,NonzeroSquareRowTable.r0.form),(297848237141534965760,NonzeroSquareRowTable.r1.form),(mw3,NonzeroSquareRowTable.r2.form),(mw3,NonzeroSquareRowTable.r3.form),(1152715762424568872960,NonzeroSquareRowTable.r6.form),(129335592692792426496,NonzeroSquareRowTable.r7.form),(788753380065234911232,NonzeroSquareRowTable.r8.form),(74462059285383741440,NonzeroSquareRowTable.r9.form),(-975733029293620,NonzeroSquareRowTable.r11.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(12,-487747337397288),(13,334018614598484),(15,355062767435950),(17,6228282536),(20,mw4),(21,mw4),(22,mw4),(23,-71012553487190)]
def wb7q : List (ℤ × Form) := [(-487747337397288,NonzeroSquareRowTable.r12.form),(334018614598484,NonzeroSquareRowTable.r13.form),(355062767435950,NonzeroSquareRowTable.r15.form),(6228282536,NonzeroSquareRowTable.r17.form),(mw4,NonzeroSquareRowTable.r20.form),(mw4,NonzeroSquareRowTable.r21.form),(mw4,NonzeroSquareRowTable.r22.form),(-71012553487190,NonzeroSquareRowTable.r23.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(24,-142025106974380),(25,mw5),(27,mw6),(28,mw5),(29,mw5),(32,mw5)]
def wb8q : List (ℤ × Form) := [(-142025106974380,NonzeroSquareRowTable.r24.form),(mw5,NonzeroSquareRowTable.r25.form),(mw6,NonzeroSquareRowTable.r27.form),(mw5,NonzeroSquareRowTable.r28.form),(mw5,NonzeroSquareRowTable.r29.form),(mw5,NonzeroSquareRowTable.r32.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(36,mw6),(39,2)]
def wb9q : List (ℤ × Form) := [(mw6,NonzeroSquareRowTable.r36.form),(2,NonzeroSquareRowTable.r39.form)]
theorem wb9_scan_active11 : scanOk active11 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active11 : valid rows active11 wb9 = true := (scan_valid_pairs rows active11 wb9 wb9q wb9_scan_active11).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows active11 wb9 wb9q wb9_scan_active11).2
theorem wb9_scan_active9 : scanOk active9 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active9 : valid rows active9 wb9 = true := (scan_valid_pairs rows active9 wb9 wb9q wb9_scan_active9).1
def wb10 : Weights := [(0,1116929444714372923392),(1,372309814904790974464),(2,mw10),(3,mw10),(6,1440910371886305640448),(7,161686814169862504448),(8,986255956396642140160),(9,93077453726197743616),(11,-1219673069286670)]
def wb10q : List (ℤ × Form) := [(1116929444714372923392,NonzeroSquareRowTable.r0.form),(372309814904790974464,NonzeroSquareRowTable.r1.form),(mw10,NonzeroSquareRowTable.r2.form),(mw10,NonzeroSquareRowTable.r3.form),(1440910371886305640448,NonzeroSquareRowTable.r6.form),(161686814169862504448,NonzeroSquareRowTable.r7.form),(986255956396642140160,NonzeroSquareRowTable.r8.form),(93077453726197743616,NonzeroSquareRowTable.r9.form),(-1219673069286670,NonzeroSquareRowTable.r11.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(12,-609691743318670),(13,417372283042580),(15,443827885275830),(17,16145432230),(20,mw11),(21,mw11),(22,mw11),(23,-88765577055166)]
def wb11q : List (ℤ × Form) := [(-609691743318670,NonzeroSquareRowTable.r12.form),(417372283042580,NonzeroSquareRowTable.r13.form),(443827885275830,NonzeroSquareRowTable.r15.form),(16145432230,NonzeroSquareRowTable.r17.form),(mw11,NonzeroSquareRowTable.r20.form),(mw11,NonzeroSquareRowTable.r21.form),(mw11,NonzeroSquareRowTable.r22.form),(-88765577055166,NonzeroSquareRowTable.r23.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(24,-177531154110332),(25,mw12),(27,mw13),(28,mw12),(29,mw12),(32,mw12)]
def wb12q : List (ℤ × Form) := [(-177531154110332,NonzeroSquareRowTable.r24.form),(mw12,NonzeroSquareRowTable.r25.form),(mw13,NonzeroSquareRowTable.r27.form),(mw12,NonzeroSquareRowTable.r28.form),(mw12,NonzeroSquareRowTable.r29.form),(mw12,NonzeroSquareRowTable.r32.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(36,mw13),(40,10)]
def wb13q : List (ℤ × Form) := [(mw13,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r40.form)]
theorem wb13_scan_active13 : scanOk active13 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active13 : valid rows active13 wb13 = true := (scan_valid_pairs rows active13 wb13 wb13q wb13_scan_active13).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows active13 wb13 wb13q wb13_scan_active13).2
theorem wb13_scan_active15 : scanOk active15 rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_active15 : valid rows active15 wb13 = true := (scan_valid_pairs rows active15 wb13 wb13q wb13_scan_active15).1
def wb14 : Weights := [(0,8935447057035499143168),(1,2978482352345166381056),(2,mw17),(3,mw17),(6,11527157550443671846912),(7,1293355918648611438592),(8,7887533750150664028160),(9,744620588086291595264),(11,-9757330230464540)]
def wb14q : List (ℤ × Form) := [(8935447057035499143168,NonzeroSquareRowTable.r0.form),(2978482352345166381056,NonzeroSquareRowTable.r1.form),(mw17,NonzeroSquareRowTable.r2.form),(mw17,NonzeroSquareRowTable.r3.form),(11527157550443671846912,NonzeroSquareRowTable.r6.form),(1293355918648611438592,NonzeroSquareRowTable.r7.form),(7887533750150664028160,NonzeroSquareRowTable.r8.form),(744620588086291595264,NonzeroSquareRowTable.r9.form),(-9757330230464540,NonzeroSquareRowTable.r11.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(12,-4877473342744880),(13,3340186124599060),(15,3550627651626070),(17,62282825360),(20,mw18),(21,mw18),(22,mw18),(23,-710125530325214)]
def wb15q : List (ℤ × Form) := [(-4877473342744880,NonzeroSquareRowTable.r12.form),(3340186124599060,NonzeroSquareRowTable.r13.form),(3550627651626070,NonzeroSquareRowTable.r15.form),(62282825360,NonzeroSquareRowTable.r17.form),(mw18,NonzeroSquareRowTable.r20.form),(mw18,NonzeroSquareRowTable.r21.form),(mw18,NonzeroSquareRowTable.r22.form),(-710125530325214,NonzeroSquareRowTable.r23.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(24,-1420251060650428),(25,mw19),(27,mw20),(28,mw19),(29,mw19),(32,mw19)]
def wb16q : List (ℤ × Form) := [(-1420251060650428,NonzeroSquareRowTable.r24.form),(mw19,NonzeroSquareRowTable.r25.form),(mw20,NonzeroSquareRowTable.r27.form),(mw19,NonzeroSquareRowTable.r28.form),(mw19,NonzeroSquareRowTable.r29.form),(mw19,NonzeroSquareRowTable.r32.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(36,mw20),(41,10)]
def wb17q : List (ℤ × Form) := [(mw20,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r41.form)]
theorem wb17_scan_active17 : scanOk active17 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active17 : valid rows active17 wb17 = true := (scan_valid_pairs rows active17 wb17 wb17q wb17_scan_active17).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows active17 wb17 wb17q wb17_scan_active17).2
theorem wb17_scan_active19 : scanOk active19 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active19 : valid rows active19 wb17 = true := (scan_valid_pairs rows active19 wb17 wb17q wb17_scan_active19).1
def wb18 : Weights := [(0,8935435500504433557504),(1,2978478500168144519168),(2,mw24),(3,mw24),(6,11527282901288428240896),(7,1293494505079587209216),(8,7890047600671452037120),(9,744619625042036129792),(11,-9757384491821700)]
def wb18q : List (ℤ × Form) := [(8935435500504433557504,NonzeroSquareRowTable.r0.form),(2978478500168144519168,NonzeroSquareRowTable.r1.form),(mw24,NonzeroSquareRowTable.r2.form),(mw24,NonzeroSquareRowTable.r3.form),(11527282901288428240896,NonzeroSquareRowTable.r6.form),(1293494505079587209216,NonzeroSquareRowTable.r7.form),(7890047600671452037120,NonzeroSquareRowTable.r8.form),(744619625042036129792,NonzeroSquareRowTable.r9.form),(-9757384491821700,NonzeroSquareRowTable.r11.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(12,-4877533915321360),(13,3338978242954860),(15,3550623059473210),(17,129163457840),(20,mw25),(21,mw25),(22,mw25),(23,-710124611894642)]
def wb19q : List (ℤ × Form) := [(-4877533915321360,NonzeroSquareRowTable.r12.form),(3338978242954860,NonzeroSquareRowTable.r13.form),(3550623059473210,NonzeroSquareRowTable.r15.form),(129163457840,NonzeroSquareRowTable.r17.form),(mw25,NonzeroSquareRowTable.r20.form),(mw25,NonzeroSquareRowTable.r21.form),(mw25,NonzeroSquareRowTable.r22.form),(-710124611894642,NonzeroSquareRowTable.r23.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(24,-1420249223789284),(25,mw26),(27,mw27),(28,mw26),(29,mw26),(32,mw26)]
def wb20q : List (ℤ × Form) := [(-1420249223789284,NonzeroSquareRowTable.r24.form),(mw26,NonzeroSquareRowTable.r25.form),(mw27,NonzeroSquareRowTable.r27.form),(mw26,NonzeroSquareRowTable.r28.form),(mw26,NonzeroSquareRowTable.r29.form),(mw26,NonzeroSquareRowTable.r32.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(36,mw27),(42,10)]
def wb21q : List (ℤ × Form) := [(mw27,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r42.form)]
theorem wb21_scan_active21 : scanOk active21 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active21 : valid rows active21 wb21 = true := (scan_valid_pairs rows active21 wb21 wb21q wb21_scan_active21).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows active21 wb21 wb21q wb21_scan_active21).2
theorem wb21_scan_active23 : scanOk active23 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active23 : valid rows active23 wb21 = true := (scan_valid_pairs rows active23 wb21 wb21q wb21_scan_active23).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    303328387 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    303328387 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    303328387 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active2⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active3 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (wb0 ++ (wb1 ++ (wb2)))
    (wb0q ++ (wb1q ++ (wb2q)))
    303328387 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, wb2_valid_active3⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    303328388 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active4⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active5 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    303328388 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active5⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    303328388 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active6⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active7 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (wb3 ++ (wb4 ++ (wb5)))
    (wb3q ++ (wb4q ++ (wb5q)))
    303328388 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active7⟩)
    (by simp only [pairs_append, wb3q_eq, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,9726541827110376377451282432),(1,1621090304518396062908547072),(5,14237936226792705725100),(6,74043284792580872603864924160),(10,6484361218073584251634188288),(11,-39944566068502068033846)]
private def b0wq : List (ℤ × Form) := [(9726541827110376377451282432,NonzeroSquareRowTable.r0.form),(1621090304518396062908547072,NonzeroSquareRowTable.r1.form),(14237936226792705725100,NonzeroSquareRowTable.r5.form),(74043284792580872603864924160,NonzeroSquareRowTable.r6.form),(6484361218073584251634188288,NonzeroSquareRowTable.r10.form),(-39944566068502068033846,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,-4637976563983143032766),(13,6183968751977524043688),(14,-7118974902579876593664),(15,18570416377488072661836),(16,30651367589710845183954),(17,5994731461994432017264),(18,5994280835227154931424),(20,mw1),(21,9905456076097338788364),(22,mw1),(23,-3091984375988762021844)]
private def b1wq : List (ℤ × Form) := [(-4637976563983143032766,NonzeroSquareRowTable.r12.form),(6183968751977524043688,NonzeroSquareRowTable.r13.form),(-7118974902579876593664,NonzeroSquareRowTable.r14.form),(18570416377488072661836,NonzeroSquareRowTable.r15.form),(30651367589710845183954,NonzeroSquareRowTable.r16.form),(5994731461994432017264,NonzeroSquareRowTable.r17.form),(5994280835227154931424,NonzeroSquareRowTable.r18.form),(mw1,NonzeroSquareRowTable.r20.form),(9905456076097338788364,NonzeroSquareRowTable.r21.form),(mw1,NonzeroSquareRowTable.r22.form),(-3091984375988762021844,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
private def b2w : Weights := [(25,mw2),(26,-5572975925401971851628),(27,1545992187994381010922),(28,mw2),(29,mw2),(30,11145951850803943703256),(31,mw2),(34,2786487962700985925814),(35,mw1)]
private def b2wq : List (ℤ × Form) := [(mw2,NonzeroSquareRowTable.r25.form),(-5572975925401971851628,NonzeroSquareRowTable.r26.form),(1545992187994381010922,NonzeroSquareRowTable.r27.form),(mw2,NonzeroSquareRowTable.r28.form),(mw2,NonzeroSquareRowTable.r29.form),(11145951850803943703256,NonzeroSquareRowTable.r30.form),(mw2,NonzeroSquareRowTable.r31.form),(2786487962700985925814,NonzeroSquareRowTable.r34.form),(mw1,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active8 : scanOk active8 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active8 : valid rows active8 b2w = true := (scan_valid_pairs rows active8 b2w b2wq b2w_scan_active8).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active8 b2w b2wq b2w_scan_active8).2
private def b3w : Weights := [(39,144703380)]
private def b3wq : List (ℤ × Form) := [(144703380,NonzeroSquareRowTable.r39.form)]
private theorem b3w_scan_active8 : scanOk active8 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active8 : valid rows active8 b3w = true := (scan_valid_pairs rows active8 b3w b3wq b3w_scan_active8).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active8 b3w b3wq b3w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    357854130280183868864697445 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, b2w_valid_active8, b3w_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active9 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (wb6 ++ (wb7 ++ (wb8 ++ (wb9))))
    (wb6q ++ (wb7q ++ (wb8q ++ (wb9q))))
    53185624627205491462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active9⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,6176263708877031182608367616),(1,1029377284812838530434727936),(5,7536357282237982842600),(6,35412004569005435473241309184),(10,4117509139251354121738911744),(11,-19830831660214646652150)]
private def b0wq : List (ℤ × Form) := [(6176263708877031182608367616,NonzeroSquareRowTable.r0.form),(1029377284812838530434727936,NonzeroSquareRowTable.r1.form),(7536357282237982842600,NonzeroSquareRowTable.r5.form),(35412004569005435473241309184,NonzeroSquareRowTable.r6.form),(4117509139251354121738911744,NonzeroSquareRowTable.r10.form),(-19830831660214646652150,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,-2945072035254016486458),(13,3926762713672021981944),(14,-3768182234737608228864),(15,8518047960655988338086),(16,13932439813504929629070),(17,2543974537450803339436),(18,2543759020308547499620),(20,5161422622469484384207),(21,2374934659768498458393),(22,2374934659768498458393),(23,-1963381356836010990972)]
private def b1wq : List (ℤ × Form) := [(-2945072035254016486458,NonzeroSquareRowTable.r12.form),(3926762713672021981944,NonzeroSquareRowTable.r13.form),(-3768182234737608228864,NonzeroSquareRowTable.r14.form),(8518047960655988338086,NonzeroSquareRowTable.r15.form),(13932439813504929629070,NonzeroSquareRowTable.r16.form),(2543974537450803339436,NonzeroSquareRowTable.r17.form),(2543759020308547499620,NonzeroSquareRowTable.r18.form),(5161422622469484384207,NonzeroSquareRowTable.r20.form),(2374934659768498458393,NonzeroSquareRowTable.r21.form),(2374934659768498458393,NonzeroSquareRowTable.r22.form),(-1963381356836010990972,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
private def b2w : Weights := [(25,mw7),(26,-2786487962700985925814),(27,981690678418005495486),(28,mw7),(29,mw7),(30,5572975925401971851628),(31,mw7),(35,3768178641118991421300)]
private def b2wq : List (ℤ × Form) := [(mw7,NonzeroSquareRowTable.r25.form),(-2786487962700985925814,NonzeroSquareRowTable.r26.form),(981690678418005495486,NonzeroSquareRowTable.r27.form),(mw7,NonzeroSquareRowTable.r28.form),(mw7,NonzeroSquareRowTable.r29.form),(5572975925401971851628,NonzeroSquareRowTable.r30.form),(mw7,NonzeroSquareRowTable.r31.form),(3768178641118991421300,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active10 : scanOk active10 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active10 : valid rows active10 b2w = true := (scan_valid_pairs rows active10 b2w b2wq b2w_scan_active10).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active10 b2w b2wq b2w_scan_active10).2
private def b3w : Weights := [(37,2786487962700985925814),(39,69205962)]
private def b3wq : List (ℤ × Form) := [(2786487962700985925814,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r39.form)]
private theorem b3w_scan_active10 : scanOk active10 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active10 : valid rows active10 b3w = true := (scan_valid_pairs rows active10 b3w b3wq b3w_scan_active10).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active10 b3w b3wq b3w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    561940155762569497305922657 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, b2w_valid_active10, b3w_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active11 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (wb6 ++ (wb7 ++ (wb8 ++ (wb9))))
    (wb6q ++ (wb7q ++ (wb8q ++ (wb9q))))
    53185624627205491462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active11⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,405233445496493992990212096),(1,67538907582748998831702016),(5,593248328753178321300),(6,3085132876286573389283328000),(10,270155630330995995326808064),(11,-1664336357966932002198)]
private def b0wq : List (ℤ × Form) := [(405233445496493992990212096,NonzeroSquareRowTable.r0.form),(67538907582748998831702016,NonzeroSquareRowTable.r1.form),(593248328753178321300,NonzeroSquareRowTable.r5.form),(3085132876286573389283328000,NonzeroSquareRowTable.r6.form),(270155630330995995326808064,NonzeroSquareRowTable.r10.form),(-1664336357966932002198,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active12 : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active12 : valid rows active12 b0w = true := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).2
private def b1w : Weights := [(12,-193230364559409138198),(13,257640486079212184264),(14,-296624447259706130432),(15,773765471701374424658),(16,1277177235712323630212),(17,249687554475950025982),(18,249648616165695993692),(20,mw8),(21,412731185804982217942),(22,mw8),(23,-128820243039606092132)]
private def b1wq : List (ℤ × Form) := [(-193230364559409138198,NonzeroSquareRowTable.r12.form),(257640486079212184264,NonzeroSquareRowTable.r13.form),(-296624447259706130432,NonzeroSquareRowTable.r14.form),(773765471701374424658,NonzeroSquareRowTable.r15.form),(1277177235712323630212,NonzeroSquareRowTable.r16.form),(249687554475950025982,NonzeroSquareRowTable.r17.form),(249648616165695993692,NonzeroSquareRowTable.r18.form),(mw8,NonzeroSquareRowTable.r20.form),(412731185804982217942,NonzeroSquareRowTable.r21.form),(mw8,NonzeroSquareRowTable.r22.form),(-128820243039606092132,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active12 : scanOk active12 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active12 : valid rows active12 b1w = true := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).2
private def b2w : Weights := [(25,mw9),(26,-232214042856786114584),(27,64410121519803046066),(28,mw9),(29,mw9),(30,464428085713572229168),(31,mw9),(34,116107021428393057292),(35,mw8)]
private def b2wq : List (ℤ × Form) := [(mw9,NonzeroSquareRowTable.r25.form),(-232214042856786114584,NonzeroSquareRowTable.r26.form),(64410121519803046066,NonzeroSquareRowTable.r27.form),(mw9,NonzeroSquareRowTable.r28.form),(mw9,NonzeroSquareRowTable.r29.form),(464428085713572229168,NonzeroSquareRowTable.r30.form),(mw9,NonzeroSquareRowTable.r31.form),(116107021428393057292,NonzeroSquareRowTable.r34.form),(mw8,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active12 : scanOk active12 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active12 : valid rows active12 b2w = true := (scan_valid_pairs rows active12 b2w b2wq b2w_scan_active12).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active12 b2w b2wq b2w_scan_active12).2
private def b3w : Weights := [(40,24117230)]
private def b3wq : List (ℤ × Form) := [(24117230,NonzeroSquareRowTable.r40.form)]
private theorem b3w_scan_active12 : scanOk active12 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active12 : valid rows active12 b3w = true := (scan_valid_pairs rows active12 b3w b3wq b3w_scan_active12).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active12 b3w b3wq b3w_scan_active12).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    14969125907659418905151285 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active12, b1w_valid_active12, b2w_valid_active12, b3w_valid_active12⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active13 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (wb10 ++ (wb11 ++ (wb12 ++ (wb13))))
    (wb10q ++ (wb11q ++ (wb12q ++ (wb13q))))
    66504440965718293450 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active13⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,1543964656414535235233906688),(1,257327442735755872538984448),(5,1884097403227897535700),(6,8852989692482897044517683200),(10,1029309770943023490155937792),(11,-4957654165695873393894)]
private def b0wq : List (ℤ × Form) := [(1543964656414535235233906688,NonzeroSquareRowTable.r0.form),(257327442735755872538984448,NonzeroSquareRowTable.r1.form),(1884097403227897535700,NonzeroSquareRowTable.r5.form),(8852989692482897044517683200,NonzeroSquareRowTable.r6.form),(1029309770943023490155937792,NonzeroSquareRowTable.r10.form),(-4957654165695873393894,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active14 : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active14 : valid rows active14 b0w = true := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).2
private def b1w : Weights := [(12,-736219719130771272294),(13,981626292174361696392),(14,-942049600022457090048),(15,2129503976271487959798),(16,3483210642851791718760),(17,635724650628752258794),(18,635612914611813963268),(20,1290369765899127939726),(21,593727637328769595974),(22,593727637328769595974),(23,-490813146087180848196)]
private def b1wq : List (ℤ × Form) := [(-736219719130771272294,NonzeroSquareRowTable.r12.form),(981626292174361696392,NonzeroSquareRowTable.r13.form),(-942049600022457090048,NonzeroSquareRowTable.r14.form),(2129503976271487959798,NonzeroSquareRowTable.r15.form),(3483210642851791718760,NonzeroSquareRowTable.r16.form),(635724650628752258794,NonzeroSquareRowTable.r17.form),(635612914611813963268,NonzeroSquareRowTable.r18.form),(1290369765899127939726,NonzeroSquareRowTable.r20.form),(593727637328769595974,NonzeroSquareRowTable.r21.form),(593727637328769595974,NonzeroSquareRowTable.r22.form),(-490813146087180848196,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active14 : scanOk active14 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active14 : valid rows active14 b1w = true := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).2
private def b2w : Weights := [(25,mw14),(26,-696642128570358343752),(27,245406573043590424098),(28,mw14),(29,mw14),(30,1393284257140716687504),(31,mw14),(35,942048701613948767850)]
private def b2wq : List (ℤ × Form) := [(mw14,NonzeroSquareRowTable.r25.form),(-696642128570358343752,NonzeroSquareRowTable.r26.form),(245406573043590424098,NonzeroSquareRowTable.r27.form),(mw14,NonzeroSquareRowTable.r28.form),(mw14,NonzeroSquareRowTable.r29.form),(1393284257140716687504,NonzeroSquareRowTable.r30.form),(mw14,NonzeroSquareRowTable.r31.form),(942048701613948767850,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active14 : scanOk active14 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active14 : valid rows active14 b2w = true := (scan_valid_pairs rows active14 b2w b2wq b2w_scan_active14).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active14 b2w b2wq b2w_scan_active14).2
private def b3w : Weights := [(37,696642128570358343752),(40,69205962)]
private def b3wq : List (ℤ × Form) := [(696642128570358343752,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r40.form)]
private theorem b3w_scan_active14 : scanOk active14 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active14 : valid rows active14 b3w = true := (scan_valid_pairs rows active14 b3w b3wq b3w_scan_active14).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active14 b3w b3wq b3w_scan_active14).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    140655839343143104450809181 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active14, b1w_valid_active14, b2w_valid_active14, b3w_valid_active14⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active15 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (wb10 ++ (wb11 ++ (wb12 ++ (wb13))))
    (wb10q ++ (wb11q ++ (wb12q ++ (wb13q))))
    66504440965718293450 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, wb13_valid_active15⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,6484361176549462742598156288),(1,1080726862758243790433026048),(5,9491957423755097718900),(6,49362189545675356946269470720),(10,4322907451032975161732104192),(11,-26629710541832361072954)]
private def b0wq : List (ℤ × Form) := [(6484361176549462742598156288,NonzeroSquareRowTable.r0.form),(1080726862758243790433026048,NonzeroSquareRowTable.r1.form),(9491957423755097718900,NonzeroSquareRowTable.r5.form),(49362189545675356946269470720,NonzeroSquareRowTable.r6.form),(4322907451032975161732104192,NonzeroSquareRowTable.r10.form),(-26629710541832361072954,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active16 : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active16 : valid rows active16 b0w = true := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).2
private def b1w : Weights := [(12,-3091984356188517924594),(13,4122645808251357232792),(14,-4745983237999869034496),(15,12380277505725291802724),(16,20434244928980902531886),(17,3996487615745344833216),(18,3996187197900493442656),(20,mw15),(21,6603637341784903635076),(22,mw15),(23,-2061322904125678616396)]
private def b1wq : List (ℤ × Form) := [(-3091984356188517924594,NonzeroSquareRowTable.r12.form),(4122645808251357232792,NonzeroSquareRowTable.r13.form),(-4745983237999869034496,NonzeroSquareRowTable.r14.form),(12380277505725291802724,NonzeroSquareRowTable.r15.form),(20434244928980902531886,NonzeroSquareRowTable.r16.form),(3996487615745344833216,NonzeroSquareRowTable.r17.form),(3996187197900493442656,NonzeroSquareRowTable.r18.form),(mw15,NonzeroSquareRowTable.r20.form),(6603637341784903635076,NonzeroSquareRowTable.r21.form),(mw15,NonzeroSquareRowTable.r22.form),(-2061322904125678616396,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active16 : scanOk active16 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active16 : valid rows active16 b1w = true := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).2
private def b2w : Weights := [(25,mw16),(26,-3715317259814709551252),(27,1030661452062839308198),(28,mw16),(29,mw16),(30,7430634519629419102504),(31,mw16),(34,1857658629907354775626),(35,mw15)]
private def b2wq : List (ℤ × Form) := [(mw16,NonzeroSquareRowTable.r25.form),(-3715317259814709551252,NonzeroSquareRowTable.r26.form),(1030661452062839308198,NonzeroSquareRowTable.r27.form),(mw16,NonzeroSquareRowTable.r28.form),(mw16,NonzeroSquareRowTable.r29.form),(7430634519629419102504,NonzeroSquareRowTable.r30.form),(mw16,NonzeroSquareRowTable.r31.form),(1857658629907354775626,NonzeroSquareRowTable.r34.form),(mw15,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active16 : scanOk active16 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active16 : valid rows active16 b2w = true := (scan_valid_pairs rows active16 b2w b2wq b2w_scan_active16).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active16 b2w b2wq b2w_scan_active16).2
private def b3w : Weights := [(41,48234460)]
private def b3wq : List (ℤ × Form) := [(48234460,NonzeroSquareRowTable.r41.form)]
private theorem b3w_scan_active16 : scanOk active16 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active16 : valid rows active16 b3w = true := (scan_valid_pairs rows active16 b3w b3wq b3w_scan_active16).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active16 b3w b3wq b3w_scan_active16).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    238569418644108539312876995 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active16, b1w_valid_active16, b2w_valid_active16, b3w_valid_active16⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active17 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (wb14 ++ (wb15 ++ (wb16 ++ (wb17))))
    (wb14q ++ (wb15q ++ (wb16q ++ (wb17q))))
    531856242863590135310 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active17⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,12352527338656114856303788032),(1,2058754556442685809383964672),(5,15072714467971590295800),(6,70824008684554694240589840384),(10,8235018225770743237535858688),(11,-39661663066487698124358)]
private def b0wq : List (ℤ × Form) := [(12352527338656114856303788032,NonzeroSquareRowTable.r0.form),(2058754556442685809383964672,NonzeroSquareRowTable.r1.form),(15072714467971590295800,NonzeroSquareRowTable.r5.form),(70824008684554694240589840384,NonzeroSquareRowTable.r6.form),(8235018225770743237535858688,NonzeroSquareRowTable.r10.form),(-39661663066487698124358,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active18 : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active18 : valid rows active18 b0w = true := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).2
private def b1w : Weights := [(12,-5890144032791192463066),(13,7853525377054923284088),(14,-7536364421222982746112),(15,17036095812235321116822),(16,27864879448610321634390),(17,5087949042330530971460),(18,5087518008046019291828),(20,10322845178846827311339),(21,4749869289124762984461),(22,4749869289124762984461),(23,-3926762688527461642044)]
private def b1wq : List (ℤ × Form) := [(-5890144032791192463066,NonzeroSquareRowTable.r12.form),(7853525377054923284088,NonzeroSquareRowTable.r13.form),(-7536364421222982746112,NonzeroSquareRowTable.r14.form),(17036095812235321116822,NonzeroSquareRowTable.r15.form),(27864879448610321634390,NonzeroSquareRowTable.r16.form),(5087949042330530971460,NonzeroSquareRowTable.r17.form),(5087518008046019291828,NonzeroSquareRowTable.r18.form),(10322845178846827311339,NonzeroSquareRowTable.r20.form),(4749869289124762984461,NonzeroSquareRowTable.r21.form),(4749869289124762984461,NonzeroSquareRowTable.r22.form),(-3926762688527461642044,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active18 : scanOk active18 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active18 : valid rows active18 b1w = true := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).2
private def b2w : Weights := [(25,mw21),(26,-5572975889722064326878),(27,1963381344263730821022),(28,mw21),(29,mw21),(30,11145951779444128653756),(31,mw21),(35,7536357233985795147900)]
private def b2wq : List (ℤ × Form) := [(mw21,NonzeroSquareRowTable.r25.form),(-5572975889722064326878,NonzeroSquareRowTable.r26.form),(1963381344263730821022,NonzeroSquareRowTable.r27.form),(mw21,NonzeroSquareRowTable.r28.form),(mw21,NonzeroSquareRowTable.r29.form),(11145951779444128653756,NonzeroSquareRowTable.r30.form),(mw21,NonzeroSquareRowTable.r31.form),(7536357233985795147900,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active18 : scanOk active18 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active18 : valid rows active18 b2w = true := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).2
private def b3w : Weights := [(37,5572975889722064326878),(41,69205962)]
private def b3wq : List (ℤ × Form) := [(5572975889722064326878,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r41.form)]
private theorem b3w_scan_active18 : scanOk active18 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active18 : valid rows active18 b3w = true := (scan_valid_pairs rows active18 b3w b3wq b3w_scan_active18).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active18 b3w b3wq b3w_scan_active18).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1123880304307779402892048217 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active18, b1w_valid_active18, b2w_valid_active18, b3w_valid_active18⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active19 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (wb14 ++ (wb15 ++ (wb16 ++ (wb17))))
    (wb14q ++ (wb15q ++ (wb16q ++ (wb17q))))
    531856242863590135310 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active19⟩)
    (by simp only [pairs_append, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,19451205259259347136422084608),(1,3241867543209891189403680768),(5,28475919597832441128900),(6,148086377113619848316678307840),(10,12967470172839564757614723072),(11,-79888144670905683256674)]
private def b0wq : List (ℤ × Form) := [(19451205259259347136422084608,NonzeroSquareRowTable.r0.form),(3241867543209891189403680768,NonzeroSquareRowTable.r1.form),(28475919597832441128900,NonzeroSquareRowTable.r5.form),(148086377113619848316678307840,NonzeroSquareRowTable.r6.form),(12967470172839564757614723072,NonzeroSquareRowTable.r10.form),(-79888144670905683256674,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active20 : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active20 : valid rows active20 b0w = true := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).2
private def b1w : Weights := [(12,-9275057439450906341754),(13,12366743252601208455672),(14,-14237973377305748176896),(15,37140742403865702468084),(16,61304506921712551477926),(17,11985002538092771712256),(18,11983133499200578162336),(20,mw22),(21,19811096791799179789716),(22,mw22),(23,-6183371626300604227836)]
private def b1wq : List (ℤ × Form) := [(-9275057439450906341754,NonzeroSquareRowTable.r12.form),(12366743252601208455672,NonzeroSquareRowTable.r13.form),(-14237973377305748176896,NonzeroSquareRowTable.r14.form),(37140742403865702468084,NonzeroSquareRowTable.r15.form),(61304506921712551477926,NonzeroSquareRowTable.r16.form),(11985002538092771712256,NonzeroSquareRowTable.r17.form),(11983133499200578162336,NonzeroSquareRowTable.r18.form),(mw22,NonzeroSquareRowTable.r20.form),(19811096791799179789716,NonzeroSquareRowTable.r21.form),(mw22,NonzeroSquareRowTable.r22.form),(-6183371626300604227836,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active20 : scanOk active20 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active20 : valid rows active20 b1w = true := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).2
private def b2w : Weights := [(25,mw23),(26,-11146273985765918450532),(27,3091685813150302113918),(28,mw23),(29,mw23),(30,22292547971531836901064),(31,mw23),(34,5573136992882959225266),(35,mw22)]
private def b2wq : List (ℤ × Form) := [(mw23,NonzeroSquareRowTable.r25.form),(-11146273985765918450532,NonzeroSquareRowTable.r26.form),(3091685813150302113918,NonzeroSquareRowTable.r27.form),(mw23,NonzeroSquareRowTable.r28.form),(mw23,NonzeroSquareRowTable.r29.form),(22292547971531836901064,NonzeroSquareRowTable.r30.form),(mw23,NonzeroSquareRowTable.r31.form),(5573136992882959225266,NonzeroSquareRowTable.r34.form),(mw22,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active20 : scanOk active20 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active20 : valid rows active20 b2w = true := (scan_valid_pairs rows active20 b2w b2wq b2w_scan_active20).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active20 b2w b2wq b2w_scan_active20).2
private def b3w : Weights := [(42,144703380)]
private def b3wq : List (ℤ × Form) := [(144703380,NonzeroSquareRowTable.r42.form)]
private theorem b3w_scan_active20 : scanOk active20 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active20 : valid rows active20 b3w = true := (scan_valid_pairs rows active20 b3w b3wq b3w_scan_active20).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active20 b3w b3wq b3w_scan_active20).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    718518038939609987656497775 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active20, b1w_valid_active20, b2w_valid_active20, b3w_valid_active20⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active21 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (wb18 ++ (wb19 ++ (wb20 ++ (wb21))))
    (wb18q ++ (wb19q ++ (wb20q ++ (wb21q))))
    532035524317281568290 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, wb21_valid_active21⟩)
    (by simp only [pairs_append, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,12351717172218334372958306304),(1,2058619528703055728826384384),(5,15072779129318804896200),(6,70823917086406999650248687616),(10,8234478114812222915305537536),(11,-39661233071625391971210)]
private def b0wq : List (ℤ × Form) := [(12351717172218334372958306304,NonzeroSquareRowTable.r0.form),(2058619528703055728826384384,NonzeroSquareRowTable.r1.form),(15072779129318804896200,NonzeroSquareRowTable.r5.form),(70823917086406999650248687616,NonzeroSquareRowTable.r6.form),(8234478114812222915305537536,NonzeroSquareRowTable.r10.form),(-39661233071625391971210,NonzeroSquareRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(12,-5889757715329329668502),(13,7853010287105772891336),(14,-7536396751927423008768),(15,17036031701095248119034),(16,27865684964414796126330),(17,5085797172458942362940),(18,5084903284323435998732),(20,10322958061100882060733),(21,4749821068217922835467),(22,4749821068217922835467),(23,-3926505143552886445668)]
private def b1wq : List (ℤ × Form) := [(-5889757715329329668502,NonzeroSquareRowTable.r12.form),(7853010287105772891336,NonzeroSquareRowTable.r13.form),(-7536396751927423008768,NonzeroSquareRowTable.r14.form),(17036031701095248119034,NonzeroSquareRowTable.r15.form),(27865684964414796126330,NonzeroSquareRowTable.r16.form),(5085797172458942362940,NonzeroSquareRowTable.r17.form),(5084903284323435998732,NonzeroSquareRowTable.r18.form),(10322958061100882060733,NonzeroSquareRowTable.r20.form),(4749821068217922835467,NonzeroSquareRowTable.r21.form),(4749821068217922835467,NonzeroSquareRowTable.r22.form),(-3926505143552886445668,NonzeroSquareRowTable.r23.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
private def b2w : Weights := [(25,mw28),(26,-5573136992882959225266),(27,1963252571776443222834),(28,mw28),(29,mw28),(30,11146273985765918450532),(31,mw28),(35,7536389564659402448100)]
private def b2wq : List (ℤ × Form) := [(mw28,NonzeroSquareRowTable.r25.form),(-5573136992882959225266,NonzeroSquareRowTable.r26.form),(1963252571776443222834,NonzeroSquareRowTable.r27.form),(mw28,NonzeroSquareRowTable.r28.form),(mw28,NonzeroSquareRowTable.r29.form),(11146273985765918450532,NonzeroSquareRowTable.r30.form),(mw28,NonzeroSquareRowTable.r31.form),(7536389564659402448100,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan_active22 : scanOk active22 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active22 : valid rows active22 b2w = true := (scan_valid_pairs rows active22 b2w b2wq b2w_scan_active22).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active22 b2w b2wq b2w_scan_active22).2
private def b3w : Weights := [(37,5573136992882959225266),(42,69205962)]
private def b3wq : List (ℤ × Form) := [(5573136992882959225266,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r42.form)]
private theorem b3w_scan_active22 : scanOk active22 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active22 : valid rows active22 b3w = true := (scan_valid_pairs rows active22 b3w b3wq b3w_scan_active22).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active22 b3w b3wq b3w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w ++ (b2w ++ (b3w))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq))))
    1125246707527785243886676351 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22, b2w_valid_active22, b3w_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active23 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (wb18 ++ (wb19 ++ (wb20 ++ (wb21))))
    (wb18q ++ (wb19q ++ (wb20q ++ (wb21q))))
    532035524317281568290 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, wb21_valid_active23⟩)
    (by simp only [pairs_append, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case23
end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
