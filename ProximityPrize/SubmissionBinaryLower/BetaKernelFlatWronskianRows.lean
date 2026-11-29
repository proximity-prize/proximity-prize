import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelFlatWronskian
section Merged_BetaKernelFlatWronskian
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace FlatWronskianRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 1048576 (n 0 (n (-4) z (n 1 z z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n (-2) z (n (-1) z z)) z) (n 0 (n (-2) z (n 2 z z)) z)), .le⟩
def r13 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r19 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r20 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r21 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r22 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end FlatWronskianRowTable
namespace flatWronskian
open FlatWronskianRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 13) || [13,14,15].contains i
def active1 (i : ℕ) : Bool := (i < 13) || [13,14,16].contains i
def active2 (i : ℕ) : Bool := (i < 13) || [13,15,17].contains i
def active3 (i : ℕ) : Bool := (i < 13) || [13,16,17].contains i
def active4 (i : ℕ) : Bool := (i < 13) || [14,15,18].contains i
def active5 (i : ℕ) : Bool := (i < 13) || [14,16,18].contains i
def active6 (i : ℕ) : Bool := (i < 13) || [15,17,18].contains i
def active7 (i : ℕ) : Bool := (i < 13) || [16,17,18].contains i
def active8 (i : ℕ) : Bool := (i < 13) || [14,15,19].contains i
def active9 (i : ℕ) : Bool := (i < 13) || [14,16,19].contains i
def active10 (i : ℕ) : Bool := (i < 13) || [15,17,19].contains i
def active11 (i : ℕ) : Bool := (i < 13) || [16,17,19].contains i
def active12 (i : ℕ) : Bool := (i < 13) || [14,15,20].contains i
def active13 (i : ℕ) : Bool := (i < 13) || [14,16,20].contains i
def active14 (i : ℕ) : Bool := (i < 13) || [15,17,20].contains i
def active15 (i : ℕ) : Bool := (i < 13) || [16,17,20].contains i
def active16 (i : ℕ) : Bool := (i < 13) || [14,15,21].contains i
def active17 (i : ℕ) : Bool := (i < 13) || [14,16,21].contains i
def active18 (i : ℕ) : Bool := (i < 13) || [15,17,21].contains i
def active19 (i : ℕ) : Bool := (i < 13) || [16,17,21].contains i
def active20 (i : ℕ) : Bool := (i < 13) || [14,15,22].contains i
def active21 (i : ℕ) : Bool := (i < 13) || [14,16,22].contains i
def active22 (i : ℕ) : Bool := (i < 13) || [15,17,22].contains i
def active23 (i : ℕ) : Bool := (i < 13) || [16,17,22].contains i
def active (branch : Fin 24) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23] branch
def Satisfies (branch : Fin 24) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 13
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 1463242012191864
def mw1 : ℤ := 365815045991202
def mw2 : ℤ := 2926484005646928
def mw3 : ℤ := 975506783064272
def wb0 : Weights := [(1,3160),(3,428),(5,-428),(6,214),(7,107),(8,214),(9,107)]
def wb0q : List (ℤ × Form) := [(3160,FlatWronskianRowTable.r1.form),(428,FlatWronskianRowTable.r3.form),(-428,FlatWronskianRowTable.r5.form),(214,FlatWronskianRowTable.r6.form),(107,FlatWronskianRowTable.r7.form),(214,FlatWronskianRowTable.r8.form),(107,FlatWronskianRowTable.r9.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(13,2)]
def wb1q : List (ℤ × Form) := [(2,FlatWronskianRowTable.r13.form)]
theorem wb1_scan_active0 : scanOk active0 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0 : valid rows active0 wb1 = true := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).2
theorem wb1_scan_active1 : scanOk active1 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active1 : valid rows active1 wb1 = true := (scan_valid_pairs rows active1 wb1 wb1q wb1_scan_active1).1
theorem wb1_scan_active2 : scanOk active2 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active2 : valid rows active2 wb1 = true := (scan_valid_pairs rows active2 wb1 wb1q wb1_scan_active2).1
theorem wb1_scan_active3 : scanOk active3 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active3 : valid rows active3 wb1 = true := (scan_valid_pairs rows active3 wb1 wb1q wb1_scan_active3).1
def wb2 : Weights := [(1,1580),(3,214),(4,1),(5,-214),(6,107),(7,53),(8,106),(9,53)]
def wb2q : List (ℤ × Form) := [(1580,FlatWronskianRowTable.r1.form),(214,FlatWronskianRowTable.r3.form),(1,FlatWronskianRowTable.r4.form),(-214,FlatWronskianRowTable.r5.form),(107,FlatWronskianRowTable.r6.form),(53,FlatWronskianRowTable.r7.form),(106,FlatWronskianRowTable.r8.form),(53,FlatWronskianRowTable.r9.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(18,1)]
def wb3q : List (ℤ × Form) := [(1,FlatWronskianRowTable.r18.form)]
theorem wb3_scan_active4 : scanOk active4 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active4 : valid rows active4 wb3 = true := (scan_valid_pairs rows active4 wb3 wb3q wb3_scan_active4).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active4 wb3 wb3q wb3_scan_active4).2
theorem wb3_scan_active5 : scanOk active5 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active5 : valid rows active5 wb3 = true := (scan_valid_pairs rows active5 wb3 wb3q wb3_scan_active5).1
theorem wb3_scan_active6 : scanOk active6 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active6 : valid rows active6 wb3 = true := (scan_valid_pairs rows active6 wb3 wb3q wb3_scan_active6).1
theorem wb3_scan_active7 : scanOk active7 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active7 : valid rows active7 wb3 = true := (scan_valid_pairs rows active7 wb3 wb3q wb3_scan_active7).1
def wb4 : Weights := [(0,5856543366253116),(2,1670186497230460),(3,1670093072992420),(4,-5325941511539250),(5,7316210060959320),(7,1931349749673693),(8,204594468867726),(9,468107737481829),(10,mw0),(11,mw0)]
def wb4q : List (ℤ × Form) := [(5856543366253116,FlatWronskianRowTable.r0.form),(1670186497230460,FlatWronskianRowTable.r2.form),(1670093072992420,FlatWronskianRowTable.r3.form),(-5325941511539250,FlatWronskianRowTable.r4.form),(7316210060959320,FlatWronskianRowTable.r5.form),(1931349749673693,FlatWronskianRowTable.r7.form),(204594468867726,FlatWronskianRowTable.r8.form),(468107737481829,FlatWronskianRowTable.r9.form),(mw0,FlatWronskianRowTable.r10.form),(mw0,FlatWronskianRowTable.r11.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(12,731621006095932),(14,mw0),(19,30)]
def wb5q : List (ℤ × Form) := [(731621006095932,FlatWronskianRowTable.r12.form),(mw0,FlatWronskianRowTable.r14.form),(30,FlatWronskianRowTable.r19.form)]
theorem wb5_scan_active8 : scanOk active8 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active8 : valid rows active8 wb5 = true := (scan_valid_pairs rows active8 wb5 wb5q wb5_scan_active8).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows active8 wb5 wb5q wb5_scan_active8).2
theorem wb5_scan_active9 : scanOk active9 rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_active9 : valid rows active9 wb5 = true := (scan_valid_pairs rows active9 wb5 wb5q wb5_scan_active9).1
def wb6 : Weights := [(0,1464128931912798),(2,417420719339270),(3,417372283042580),(4,-1331483655827490),(5,1829075229956010),(7,482834304918144),(8,51130994858283),(9,117019258926942),(10,mw1),(11,mw1)]
def wb6q : List (ℤ × Form) := [(1464128931912798,FlatWronskianRowTable.r0.form),(417420719339270,FlatWronskianRowTable.r2.form),(417372283042580,FlatWronskianRowTable.r3.form),(-1331483655827490,FlatWronskianRowTable.r4.form),(1829075229956010,FlatWronskianRowTable.r5.form),(482834304918144,FlatWronskianRowTable.r7.form),(51130994858283,FlatWronskianRowTable.r8.form),(117019258926942,FlatWronskianRowTable.r9.form),(mw1,FlatWronskianRowTable.r10.form),(mw1,FlatWronskianRowTable.r11.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(12,182907522995601),(14,mw1),(20,30)]
def wb7q : List (ℤ × Form) := [(182907522995601,FlatWronskianRowTable.r12.form),(mw1,FlatWronskianRowTable.r14.form),(30,FlatWronskianRowTable.r20.form)]
theorem wb7_scan_active12 : scanOk active12 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active12 : valid rows active12 wb7 = true := (scan_valid_pairs rows active12 wb7 wb7q wb7_scan_active12).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows active12 wb7 wb7q wb7_scan_active12).2
theorem wb7_scan_active13 : scanOk active13 rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_active13 : valid rows active13 wb7 = true := (scan_valid_pairs rows active13 wb7 wb7q wb7_scan_active13).1
def wb8 : Weights := [(0,11713086657512052),(2,3340372973075140),(3,3340186124599060),(4,-10651882954878210),(5,14632420028234640),(7,3862699474615641),(8,409188935113962),(9,936215468968713),(10,mw2),(11,mw2)]
def wb8q : List (ℤ × Form) := [(11713086657512052,FlatWronskianRowTable.r0.form),(3340372973075140,FlatWronskianRowTable.r2.form),(3340186124599060,FlatWronskianRowTable.r3.form),(-10651882954878210,FlatWronskianRowTable.r4.form),(14632420028234640,FlatWronskianRowTable.r5.form),(3862699474615641,FlatWronskianRowTable.r7.form),(409188935113962,FlatWronskianRowTable.r8.form),(936215468968713,FlatWronskianRowTable.r9.form),(mw2,FlatWronskianRowTable.r10.form),(mw2,FlatWronskianRowTable.r11.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(12,1463242002823464),(14,mw2),(21,30)]
def wb9q : List (ℤ × Form) := [(1463242002823464,FlatWronskianRowTable.r12.form),(mw2,FlatWronskianRowTable.r14.form),(30,FlatWronskianRowTable.r21.form)]
theorem wb9_scan_active16 : scanOk active16 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active16 : valid rows active16 wb9 = true := (scan_valid_pairs rows active16 wb9 wb9q wb9_scan_active16).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows active16 wb9 wb9q wb9_scan_active16).2
theorem wb9_scan_active17 : scanOk active17 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active17 : valid rows active17 wb9 = true := (scan_valid_pairs rows active17 wb9 wb9q wb9_scan_active17).1
def wb10 : Weights := [(0,3904343793436068),(2,1113121911109460),(3,1112992747651620),(4,-3550623059473210),(5,4877533915321360),(7,1287558138204469),(8,136349318748258),(9,312051355140197),(10,mw3),(11,mw3)]
def wb10q : List (ℤ × Form) := [(3904343793436068,FlatWronskianRowTable.r0.form),(1113121911109460,FlatWronskianRowTable.r2.form),(1112992747651620,FlatWronskianRowTable.r3.form),(-3550623059473210,FlatWronskianRowTable.r4.form),(4877533915321360,FlatWronskianRowTable.r5.form),(1287558138204469,FlatWronskianRowTable.r7.form),(136349318748258,FlatWronskianRowTable.r8.form),(312051355140197,FlatWronskianRowTable.r9.form),(mw3,FlatWronskianRowTable.r10.form),(mw3,FlatWronskianRowTable.r11.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(12,487753391532136),(14,mw3),(22,10)]
def wb11q : List (ℤ × Form) := [(487753391532136,FlatWronskianRowTable.r12.form),(mw3,FlatWronskianRowTable.r14.form),(10,FlatWronskianRowTable.r22.form)]
theorem wb11_scan_active20 : scanOk active20 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active20 : valid rows active20 wb11 = true := (scan_valid_pairs rows active20 wb11 wb11q wb11_scan_active20).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows active20 wb11 wb11q wb11_scan_active20).2
theorem wb11_scan_active21 : scanOk active21 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active21 : valid rows active21 wb11 = true := (scan_valid_pairs rows active21 wb11 wb11q wb11_scan_active21).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    606657095 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    606657095 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    606657095 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active2⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active3 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    606657095 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active3⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    303328547 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active4⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active5 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    303328547 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active5⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    303328547 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active6⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active7 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (wb2 ++ (wb3))
    (wb2q ++ (wb3q))
    303328547 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active7⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active8 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (wb4 ++ (wb5))
    (wb4q ++ (wb5q))
    48142650979358677027 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active8⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active9 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (wb4 ++ (wb5))
    (wb4q ++ (wb5q))
    48142650979358677027 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb4 wb4_valid_common, wb5_valid_active9⟩)
    (by simp only [pairs_append, wb4q_eq, wb5q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,9581280000896268),(2,2672298395568736),(3,2672148916787872),(4,-8521506418462800),(5,11705936097534912),(8,186810740260840),(9,1691187823592195),(10,2569565385639205),(11,2130376604615700)]
private def b0wq : List (ℤ × Form) := [(9581280000896268,FlatWronskianRowTable.r0.form),(2672298395568736,FlatWronskianRowTable.r2.form),(2672148916787872,FlatWronskianRowTable.r3.form),(-8521506418462800,FlatWronskianRowTable.r4.form),(11705936097534912,FlatWronskianRowTable.r5.form),(186810740260840,FlatWronskianRowTable.r8.form),(1691187823592195,FlatWronskianRowTable.r9.form),(2569565385639205,FlatWronskianRowTable.r10.form),(2130376604615700,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,1065188302307850),(15,87837756204701),(17,2130376604615700),(19,48)]
private def b1wq : List (ℤ × Form) := [(1065188302307850,FlatWronskianRowTable.r12.form),(87837756204701,FlatWronskianRowTable.r15.form),(2130376604615700,FlatWronskianRowTable.r17.form),(48,FlatWronskianRowTable.r19.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    40185280888426389322 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,17030753270182572),(2,4676522192245288),(3,4676260604378776),(4,-14912636232309900),(5,20485388170686096),(8,151243283047068),(9,2937619252235166),(10,4518698863919784),(11,3464645789463372)]
private def b0wq : List (ℤ × Form) := [(17030753270182572,FlatWronskianRowTable.r0.form),(4676522192245288,FlatWronskianRowTable.r2.form),(4676260604378776,FlatWronskianRowTable.r3.form),(-14912636232309900,FlatWronskianRowTable.r4.form),(20485388170686096,FlatWronskianRowTable.r5.form),(151243283047068,FlatWronskianRowTable.r8.form),(2937619252235166,FlatWronskianRowTable.r9.form),(4518698863919784,FlatWronskianRowTable.r10.form),(3464645789463372,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(12,1732322894731686),(16,263513268614103),(17,3728159058077475),(19,84)]
private def b1wq : List (ℤ × Form) := [(1732322894731686,FlatWronskianRowTable.r12.form),(263513268614103,FlatWronskianRowTable.r16.form),(3728159058077475,FlatWronskianRowTable.r17.form),(84,FlatWronskianRowTable.r19.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    24272003948574005776 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active12 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (wb6 ++ (wb7))
    (wb6q ++ (wb7q))
    12112908621930239756 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, wb7_valid_active12⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active13 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (wb6 ++ (wb7))
    (wb6q ++ (wb7q))
    12112908621930239756 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb6 wb6_valid_common, wb7_valid_active13⟩)
    (by simp only [pairs_append, wb6q_eq, wb7q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,2395316902315404),(2,667873150942832),(3,667795652868128),(4,-2130373849323984),(5,2926520367929616),(8,46669184269968),(9,422779688883231),(10,642407235778761),(11,532593462330996)]
private def b0wq : List (ℤ × Form) := [(2395316902315404,FlatWronskianRowTable.r0.form),(667873150942832,FlatWronskianRowTable.r2.form),(667795652868128,FlatWronskianRowTable.r3.form),(-2130373849323984,FlatWronskianRowTable.r4.form),(2926520367929616,FlatWronskianRowTable.r5.form),(46669184269968,FlatWronskianRowTable.r8.form),(422779688883231,FlatWronskianRowTable.r9.form),(642407235778761,FlatWronskianRowTable.r10.form),(532593462330996,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active14 : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active14 : valid rows active14 b0w = true := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).2
private def b1w : Weights := [(12,266296731165498),(15,21962754689553),(17,532593462330996),(20,48)]
private def b1wq : List (ℤ × Form) := [(266296731165498,FlatWronskianRowTable.r12.form),(21962754689553,FlatWronskianRowTable.r15.form),(532593462330996,FlatWronskianRowTable.r17.form),(48,FlatWronskianRowTable.r20.form)]
private theorem b1w_scan_active14 : scanOk active14 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active14 : valid rows active14 b1w = true := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    10168522943612375858 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active14, b1w_valid_active14⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,4257692843120616),(2,1168778014149956),(3,1168642392519224),(4,-3728154236316972),(5,5121410643876828),(8,37745563093338),(9,734373766873266),(10,1129703351285220),(11,866150295010584)]
private def b0wq : List (ℤ × Form) := [(4257692843120616,FlatWronskianRowTable.r0.form),(1168778014149956,FlatWronskianRowTable.r2.form),(1168642392519224,FlatWronskianRowTable.r3.form),(-3728154236316972,FlatWronskianRowTable.r4.form),(5121410643876828,FlatWronskianRowTable.r5.form),(37745563093338,FlatWronskianRowTable.r8.form),(734373766873266,FlatWronskianRowTable.r9.form),(1129703351285220,FlatWronskianRowTable.r10.form),(866150295010584,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active15 : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active15 : valid rows active15 b0w = true := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).2
private def b1w : Weights := [(12,433075147505292),(16,65888264068659),(17,932038559079243),(20,84)]
private def b1wq : List (ℤ × Form) := [(433075147505292,FlatWronskianRowTable.r12.form),(65888264068659,FlatWronskianRowTable.r16.form),(932038559079243,FlatWronskianRowTable.r17.form),(84,FlatWronskianRowTable.r20.form)]
private theorem b1w_scan_active15 : scanOk active15 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active15 : valid rows active15 b1w = true := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6280117402022639264 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active15, b1w_valid_active15⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active16 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (wb8 ++ (wb9))
    (wb8q ++ (wb9q))
    96285301333181853079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active16⟩)
    (by simp only [pairs_append, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active17 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (wb8 ++ (wb9))
    (wb8q ++ (wb9q))
    96285301333181853079 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb8 wb8_valid_common, wb9_valid_active17⟩)
    (by simp only [pairs_append, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,19162559879103084),(2,5344596756920224),(3,5344297799358496),(4,-17043012727805136),(5,23411872045175424),(8,373621478126472),(9,3382375625526699),(10,5139130738375869),(11,4260753181951284)]
private def b0wq : List (ℤ × Form) := [(19162559879103084,FlatWronskianRowTable.r0.form),(5344596756920224,FlatWronskianRowTable.r2.form),(5344297799358496,FlatWronskianRowTable.r3.form),(-17043012727805136,FlatWronskianRowTable.r4.form),(23411872045175424,FlatWronskianRowTable.r5.form),(373621478126472,FlatWronskianRowTable.r8.form),(3382375625526699,FlatWronskianRowTable.r9.form),(5139130738375869,FlatWronskianRowTable.r10.form),(4260753181951284,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active18 : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active18 : valid rows active18 b0w = true := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).2
private def b1w : Weights := [(12,2130376590975642),(15,175675511284917),(17,4260753181951284),(21,48)]
private def b1wq : List (ℤ × Form) := [(2130376590975642,FlatWronskianRowTable.r12.form),(175675511284917,FlatWronskianRowTable.r15.form),(4260753181951284,FlatWronskianRowTable.r17.form),(48,FlatWronskianRowTable.r21.form)]
private theorem b1w_scan_active18 : scanOk active18 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active18 : valid rows active18 b1w = true := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    80370561247653710074 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active18, b1w_valid_active18⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,4865929474612164),(2,1336149189230056),(3,1336074449839624),(4,-4260753181951284),(5,5852968011293856),(8,43212366307356),(9,839319780978642),(10,1291056809997000),(11,989898790651428)]
private def b0wq : List (ℤ × Form) := [(4865929474612164,FlatWronskianRowTable.r0.form),(1336149189230056,FlatWronskianRowTable.r2.form),(1336074449839624,FlatWronskianRowTable.r3.form),(-4260753181951284,FlatWronskianRowTable.r4.form),(5852968011293856,FlatWronskianRowTable.r5.form),(43212366307356,FlatWronskianRowTable.r8.form),(839319780978642,FlatWronskianRowTable.r9.form),(1291056809997000,FlatWronskianRowTable.r10.form),(989898790651428,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active19 : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active19 : valid rows active19 b0w = true := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).2
private def b1w : Weights := [(12,494949395325714),(16,75289504836393),(17,1065188295487821),(21,12)]
private def b1wq : List (ℤ × Form) := [(494949395325714,FlatWronskianRowTable.r12.form),(75289504836393,FlatWronskianRowTable.r16.form),(1065188295487821,FlatWronskianRowTable.r17.form),(12,FlatWronskianRowTable.r21.form)]
private theorem b1w_scan_active19 : scanOk active19 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active19 : valid rows active19 b1w = true := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6934858222943295856 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active19, b1w_valid_active19⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active20 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (wb10 ++ (wb11))
    (wb10q ++ (wb11q))
    32301089449968805691 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active20⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active21 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (wb10 ++ (wb11))
    (wb10q ++ (wb11q))
    32301089449968805691 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active21⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,19162535095833780),(2,5342985173325408),(3,5342365188727776),(4,-17042990685471408),(5,23412162793542528),(8,373353471764536),(9,3382237489408157),(10,5139257853327547),(11,4260747671367852)]
private def b0wq : List (ℤ × Form) := [(19162535095833780,FlatWronskianRowTable.r0.form),(5342985173325408,FlatWronskianRowTable.r2.form),(5342365188727776,FlatWronskianRowTable.r3.form),(-17042990685471408,FlatWronskianRowTable.r4.form),(23412162793542528,FlatWronskianRowTable.r5.form),(373353471764536,FlatWronskianRowTable.r8.form),(3382237489408157,FlatWronskianRowTable.r9.form),(5139257853327547,FlatWronskianRowTable.r10.form),(4260747671367852,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(12,2130373835683926),(15,175702036391939),(17,4260747671367852),(22,48)]
private def b1wq : List (ℤ × Form) := [(2130373835683926,FlatWronskianRowTable.r12.form),(175702036391939,FlatWronskianRowTable.r15.form),(4260747671367852,FlatWronskianRowTable.r17.form),(48,FlatWronskianRowTable.r22.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    81348183019699938294 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,11353847508961644),(2,3116741351106488),(3,3116379693424536),(4,-9941744566524988),(5,13657094962899808),(8,100654834268020),(9,1958330032455430),(10,3012542250807064),(11,2309734105239308)]
private def b0wq : List (ℤ × Form) := [(11353847508961644,FlatWronskianRowTable.r0.form),(3116741351106488,FlatWronskianRowTable.r2.form),(3116379693424536,FlatWronskianRowTable.r3.form),(-9941744566524988,FlatWronskianRowTable.r4.form),(13657094962899808,FlatWronskianRowTable.r5.form),(100654834268020,FlatWronskianRowTable.r8.form),(1958330032455430,FlatWronskianRowTable.r9.form),(3012542250807064,FlatWronskianRowTable.r10.form),(2309734105239308,FlatWronskianRowTable.r11.form)]
private theorem b0w_scan_active23 : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active23 : valid rows active23 b0w = true := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).2
private def b1w : Weights := [(12,1154867052619654),(16,175702036391939),(17,2485436141631247),(22,28)]
private def b1wq : List (ℤ × Form) := [(1154867052619654,FlatWronskianRowTable.r12.form),(175702036391939,FlatWronskianRowTable.r16.form),(2485436141631247,FlatWronskianRowTable.r17.form),(28,FlatWronskianRowTable.r22.form)]
private theorem b1w_scan_active23 : scanOk active23 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active23 : valid rows active23 b1w = true := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    16746979626545391184 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active23, b1w_valid_active23⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case23
end flatWronskian
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelFlatWronskian

-- merged module BetaKernelFlatWronskianRows
section Merged_BetaKernelFlatWronskianRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
open FlatWronskianRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.flatWronskian.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.flatWronskian.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.flatWronskian.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.flatWronskian.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.flatWronskian.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.flatWronskian.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.flatWronskian.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.flatWronskian.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.flatWronskian.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.flatWronskian.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.flatWronskian.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((1048576 : ℚ) + (x 11)) ≤ ((x 9) + (x 8) + (x 12) + ((4 : ℚ) * (x 3))))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.flatWronskian.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 12)) ≤ ((x 11) + ((2 : ℚ) * (x 3)) + ((2 : ℚ) * (x 4))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.flatWronskian.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.flatWronskian.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.flatWronskian.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 8))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.flatWronskian.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 9))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.flatWronskian.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.flatWronskian.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.flatWronskian.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate13 x ∨ Predicate18 x ∨ Predicate19 x ∨ Predicate20 x ∨ Predicate21 x ∨ Predicate22 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate14 x ∨ Predicate17 x
def PolarLower (x : ℕ → ℚ) : Prop := Predicate15 x ∨ Predicate16 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case0.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate15 x hx u
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case1.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate16 x hx u
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case2.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate15 x hx u
  · exact predicate17 x hx h
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case3.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate16 x hx u
  · exact predicate17 x hx h
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case4.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate18 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case5.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate18 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case6.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case7.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case8.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate19 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case9.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate19 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case10.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case11.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case12.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate20 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case13.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate20 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case14.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case15.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case16.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate21 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case17.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate21 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case18.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case19.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case20.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate22 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case21.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate22 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case22.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case23.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (price : PriceFailure x) (companion : CompanionUpper x) (polar : PolarLower x) : False := by
  have rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i := by
    suffices proof : ∀ i : Fin 13, BetaKernel.flatWronskian.Holds x i.val by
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
  rcases price with p|p|p|p|p|p <;> rcases companion with h|h <;> rcases polar with u|u
  · exact exclude_case0 x hx rows p h u
  · exact exclude_case1 x hx rows p h u
  · exact exclude_case2 x hx rows p h u
  · exact exclude_case3 x hx rows p h u
  · exact exclude_case4 x hx rows p h u
  · exact exclude_case5 x hx rows p h u
  · exact exclude_case6 x hx rows p h u
  · exact exclude_case7 x hx rows p h u
  · exact exclude_case8 x hx rows p h u
  · exact exclude_case9 x hx rows p h u
  · exact exclude_case10 x hx rows p h u
  · exact exclude_case11 x hx rows p h u
  · exact exclude_case12 x hx rows p h u
  · exact exclude_case13 x hx rows p h u
  · exact exclude_case14 x hx rows p h u
  · exact exclude_case15 x hx rows p h u
  · exact exclude_case16 x hx rows p h u
  · exact exclude_case17 x hx rows p h u
  · exact exclude_case18 x hx rows p h u
  · exact exclude_case19 x hx rows p h u
  · exact exclude_case20 x hx rows p h u
  · exact exclude_case21 x hx rows p h u
  · exact exclude_case22 x hx rows p h u
  · exact exclude_case23 x hx rows p h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian

end Merged_BetaKernelFlatWronskianRows
