import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLoss
section Merged_BetaKernelTerminalTransportLoss
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLossRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-2) z z)))), .eq⟩
def r16 : Row := ⟨(n 24 (n (-9) (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 4 (n (-2) z z) z) (n 4 z z)))), .le⟩
def r17 : Row := ⟨(n 58720256 (n 0 (n 0 (n (-8) (n (-7) z z) z) (n (-56) (n (-34) z z) z)) (n (-232) (n 0 (n (-48) z z) z) (n 56 z z))) (n 0 (n (-336) z z) (n 336 (n (-56) z z) z))), .le⟩
def r18 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r22 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r23 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r24 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r25 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end TerminalTransportLossRowTable
namespace terminalTransportLoss
open TerminalTransportLossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,20].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [19,21].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [20,21].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [19,22].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [20,22].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [19,23].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [20,23].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [19,24].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [20,24].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [19,25].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [20,25].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 3195564906923550
def mw1 : ℤ := 6036067046411150
def mw2 : ℤ := 798890193496494
def mw3 : ℤ := 1509014809937822
def mw4 : ℤ := 6391129772926926
def mw5 : ℤ := 12072134015528638
def mw6 : ℤ := 6391121507051778
def mw7 : ℤ := 12072118402208914
def wb0 : Weights := [(24,216)]
def wb0q : List (ℤ × Form) := [(216,TerminalTransportLossRowTable.r24.form)]
theorem wb0_scan_active8 : scanOk active8 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active8 : valid rows active8 wb0 = true := (scan_valid_pairs rows active8 wb0 wb0q wb0_scan_active8).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows active8 wb0 wb0q wb0_scan_active8).2
theorem wb0_scan_active9 : scanOk active9 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active9 : valid rows active9 wb0 = true := (scan_valid_pairs rows active9 wb0 wb0q wb0_scan_active9).1
def wb1 : Weights := [(25,216)]
def wb1q : List (ℤ × Form) := [(216,TerminalTransportLossRowTable.r25.form)]
theorem wb1_scan_active10 : scanOk active10 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active10 : valid rows active10 wb1 = true := (scan_valid_pairs rows active10 wb1 wb1q wb1_scan_active10).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active10 wb1 wb1q wb1_scan_active10).2
theorem wb1_scan_active11 : scanOk active11 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active11 : valid rows active11 wb1 = true := (scan_valid_pairs rows active11 wb1 wb1q wb1_scan_active11).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,11128),(2,114360),(3,11128),(5,-46224),(6,23112),(7,3103),(8,749),(9,1926),(10,1284),(11,1819)]
private def b0wq : List (ℤ × Form) := [(11128,TerminalTransportLossRowTable.r1.form),(114360,TerminalTransportLossRowTable.r2.form),(11128,TerminalTransportLossRowTable.r3.form),(-46224,TerminalTransportLossRowTable.r5.form),(23112,TerminalTransportLossRowTable.r6.form),(3103,TerminalTransportLossRowTable.r7.form),(749,TerminalTransportLossRowTable.r8.form),(1926,TerminalTransportLossRowTable.r9.form),(1284,TerminalTransportLossRowTable.r10.form),(1819,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,-9630),(13,3638),(14,1926),(15,5992),(16,1177),(17,107),(18,48),(19,3638)]
private def b1wq : List (ℤ × Form) := [(-9630,TerminalTransportLossRowTable.r12.form),(3638,TerminalTransportLossRowTable.r13.form),(1926,TerminalTransportLossRowTable.r14.form),(5992,TerminalTransportLossRowTable.r15.form),(1177,TerminalTransportLossRowTable.r16.form),(107,TerminalTransportLossRowTable.r17.form),(48,TerminalTransportLossRowTable.r18.form),(3638,TerminalTransportLossRowTable.r19.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    13019689855 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,11128),(2,114360),(3,11128),(5,-46224),(6,23112),(7,3103),(8,749),(9,5564),(10,1284)]
private def b0wq : List (ℤ × Form) := [(11128,TerminalTransportLossRowTable.r1.form),(114360,TerminalTransportLossRowTable.r2.form),(11128,TerminalTransportLossRowTable.r3.form),(-46224,TerminalTransportLossRowTable.r5.form),(23112,TerminalTransportLossRowTable.r6.form),(3103,TerminalTransportLossRowTable.r7.form),(749,TerminalTransportLossRowTable.r8.form),(5564,TerminalTransportLossRowTable.r9.form),(1284,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(12,-9630),(13,3638),(14,1926),(15,5992),(16,1177),(17,107),(18,48),(20,1819)]
private def b1wq : List (ℤ × Form) := [(-9630,TerminalTransportLossRowTable.r12.form),(3638,TerminalTransportLossRowTable.r13.form),(1926,TerminalTransportLossRowTable.r14.form),(5992,TerminalTransportLossRowTable.r15.form),(1177,TerminalTransportLossRowTable.r16.form),(107,TerminalTransportLossRowTable.r17.form),(48,TerminalTransportLossRowTable.r18.form),(1819,TerminalTransportLossRowTable.r20.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    13019689855 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,5512),(2,57000),(3,5560),(4,24),(5,-22944),(6,11472),(7,1537),(8,371),(9,954),(10,636),(11,901)]
private def b0wq : List (ℤ × Form) := [(5512,TerminalTransportLossRowTable.r1.form),(57000,TerminalTransportLossRowTable.r2.form),(5560,TerminalTransportLossRowTable.r3.form),(24,TerminalTransportLossRowTable.r4.form),(-22944,TerminalTransportLossRowTable.r5.form),(11472,TerminalTransportLossRowTable.r6.form),(1537,TerminalTransportLossRowTable.r7.form),(371,TerminalTransportLossRowTable.r8.form),(954,TerminalTransportLossRowTable.r9.form),(636,TerminalTransportLossRowTable.r10.form),(901,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(12,-4770),(13,1802),(14,954),(15,2968),(16,583),(17,53),(19,1802),(21,24)]
private def b1wq : List (ℤ × Form) := [(-4770,TerminalTransportLossRowTable.r12.form),(1802,TerminalTransportLossRowTable.r13.form),(954,TerminalTransportLossRowTable.r14.form),(2968,TerminalTransportLossRowTable.r15.form),(583,TerminalTransportLossRowTable.r16.form),(53,TerminalTransportLossRowTable.r17.form),(1802,TerminalTransportLossRowTable.r19.form),(24,TerminalTransportLossRowTable.r21.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6517041553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,5512),(2,57000),(3,5560),(4,24),(5,-22944),(6,11472),(7,1537),(8,371),(9,2756),(10,636)]
private def b0wq : List (ℤ × Form) := [(5512,TerminalTransportLossRowTable.r1.form),(57000,TerminalTransportLossRowTable.r2.form),(5560,TerminalTransportLossRowTable.r3.form),(24,TerminalTransportLossRowTable.r4.form),(-22944,TerminalTransportLossRowTable.r5.form),(11472,TerminalTransportLossRowTable.r6.form),(1537,TerminalTransportLossRowTable.r7.form),(371,TerminalTransportLossRowTable.r8.form),(2756,TerminalTransportLossRowTable.r9.form),(636,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active3 : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3 : valid rows active3 b0w = true := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).2
private def b1w : Weights := [(12,-4770),(13,1802),(14,954),(15,2968),(16,583),(17,53),(20,901),(21,24)]
private def b1wq : List (ℤ × Form) := [(-4770,TerminalTransportLossRowTable.r12.form),(1802,TerminalTransportLossRowTable.r13.form),(954,TerminalTransportLossRowTable.r14.form),(2968,TerminalTransportLossRowTable.r15.form),(583,TerminalTransportLossRowTable.r16.form),(53,TerminalTransportLossRowTable.r17.form),(901,TerminalTransportLossRowTable.r20.form),(24,TerminalTransportLossRowTable.r21.form)]
private theorem b1w_scan_active3 : scanOk active3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3 : valid rows active3 b1w = true := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    6517041553 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3, b1w_valid_active3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,45728622234471360),(1,11489431416336904),(2,27835269798293064),(3,1419578415229912),(4,-38346778883082600),(7,5148410127821275),(8,1242719686025825),(9,mw0),(10,2130376604615700),(11,3018033523205575)]
private def b0wq : List (ℤ × Form) := [(45728622234471360,TerminalTransportLossRowTable.r0.form),(11489431416336904,TerminalTransportLossRowTable.r1.form),(27835269798293064,TerminalTransportLossRowTable.r2.form),(1419578415229912,TerminalTransportLossRowTable.r3.form),(-38346778883082600,TerminalTransportLossRowTable.r4.form),(5148410127821275,TerminalTransportLossRowTable.r7.form),(1242719686025825,TerminalTransportLossRowTable.r8.form),(mw0,TerminalTransportLossRowTable.r9.form),(2130376604615700,TerminalTransportLossRowTable.r10.form),(3018033523205575,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active4 : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4 : valid rows active4 b0w = true := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).2
private def b1w : Weights := [(12,-15977824534617750),(13,mw1),(14,mw0),(15,9941757488206600),(16,1952845220897725),(17,177531383717975),(19,mw1),(22,216)]
private def b1wq : List (ℤ × Form) := [(-15977824534617750,TerminalTransportLossRowTable.r12.form),(mw1,TerminalTransportLossRowTable.r13.form),(mw0,TerminalTransportLossRowTable.r14.form),(9941757488206600,TerminalTransportLossRowTable.r15.form),(1952845220897725,TerminalTransportLossRowTable.r16.form),(177531383717975,TerminalTransportLossRowTable.r17.form),(mw1,TerminalTransportLossRowTable.r19.form),(216,TerminalTransportLossRowTable.r22.form)]
private theorem b1w_scan_active4 : scanOk active4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4 : valid rows active4 b1w = true := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    42345624777251239483 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4, b1w_valid_active4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,45728622234471360),(1,11489431416336904),(2,27835269798293064),(3,1419578415229912),(4,-38346778883082600),(7,5148410127821275),(8,1242719686025825),(9,9231631953334700),(10,2130376604615700)]
private def b0wq : List (ℤ × Form) := [(45728622234471360,TerminalTransportLossRowTable.r0.form),(11489431416336904,TerminalTransportLossRowTable.r1.form),(27835269798293064,TerminalTransportLossRowTable.r2.form),(1419578415229912,TerminalTransportLossRowTable.r3.form),(-38346778883082600,TerminalTransportLossRowTable.r4.form),(5148410127821275,TerminalTransportLossRowTable.r7.form),(1242719686025825,TerminalTransportLossRowTable.r8.form),(9231631953334700,TerminalTransportLossRowTable.r9.form),(2130376604615700,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active5 : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5 : valid rows active5 b0w = true := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).2
private def b1w : Weights := [(12,-15977824534617750),(13,mw1),(14,mw0),(15,9941757488206600),(16,1952845220897725),(17,177531383717975),(20,3018033523205575),(22,216)]
private def b1wq : List (ℤ × Form) := [(-15977824534617750,TerminalTransportLossRowTable.r12.form),(mw1,TerminalTransportLossRowTable.r13.form),(mw0,TerminalTransportLossRowTable.r14.form),(9941757488206600,TerminalTransportLossRowTable.r15.form),(1952845220897725,TerminalTransportLossRowTable.r16.form),(177531383717975,TerminalTransportLossRowTable.r17.form),(3018033523205575,TerminalTransportLossRowTable.r20.form),(216,TerminalTransportLossRowTable.r22.form)]
private theorem b1w_scan_active5 : scanOk active5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5 : valid rows active5 b1w = true := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    42345624777251239483 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5, b1w_valid_active5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,11432321351324184),(1,2872534717284016),(2,6961516332201648),(3,354713566884496),(4,-9586682321957928),(7,1287100867299907),(8,310679519693081),(9,mw2),(10,532593462330996),(11,754507404968911)]
private def b0wq : List (ℤ × Form) := [(11432321351324184,TerminalTransportLossRowTable.r0.form),(2872534717284016,TerminalTransportLossRowTable.r1.form),(6961516332201648,TerminalTransportLossRowTable.r2.form),(354713566884496,TerminalTransportLossRowTable.r3.form),(-9586682321957928,TerminalTransportLossRowTable.r4.form),(1287100867299907,TerminalTransportLossRowTable.r7.form),(310679519693081,TerminalTransportLossRowTable.r8.form),(mw2,TerminalTransportLossRowTable.r9.form),(532593462330996,TerminalTransportLossRowTable.r10.form),(754507404968911,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active6 : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6 : valid rows active6 b0w = true := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).2
private def b1w : Weights := [(12,-3994450967482470),(13,mw3),(14,mw2),(15,2485436157544648),(16,488210673803413),(17,44382788527583),(19,mw3),(23,216)]
private def b1wq : List (ℤ × Form) := [(-3994450967482470,TerminalTransportLossRowTable.r12.form),(mw3,TerminalTransportLossRowTable.r13.form),(mw2,TerminalTransportLossRowTable.r14.form),(2485436157544648,TerminalTransportLossRowTable.r15.form),(488210673803413,TerminalTransportLossRowTable.r16.form),(44382788527583,TerminalTransportLossRowTable.r17.form),(mw3,TerminalTransportLossRowTable.r19.form),(216,TerminalTransportLossRowTable.r23.form)]
private theorem b1w_scan_active6 : scanOk active6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6 : valid rows active6 b1w = true := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    11077726829822433835 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6, b1w_valid_active6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,11432321351324184),(1,2872534717284016),(2,6961516332201648),(3,354713566884496),(4,-9586682321957928),(7,1287100867299907),(8,310679519693081),(9,2307905003434316),(10,532593462330996)]
private def b0wq : List (ℤ × Form) := [(11432321351324184,TerminalTransportLossRowTable.r0.form),(2872534717284016,TerminalTransportLossRowTable.r1.form),(6961516332201648,TerminalTransportLossRowTable.r2.form),(354713566884496,TerminalTransportLossRowTable.r3.form),(-9586682321957928,TerminalTransportLossRowTable.r4.form),(1287100867299907,TerminalTransportLossRowTable.r7.form),(310679519693081,TerminalTransportLossRowTable.r8.form),(2307905003434316,TerminalTransportLossRowTable.r9.form),(532593462330996,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active7 : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active7 : valid rows active7 b0w = true := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).2
private def b1w : Weights := [(12,-3994450967482470),(13,mw3),(14,mw2),(15,2485436157544648),(16,488210673803413),(17,44382788527583),(20,754507404968911),(23,216)]
private def b1wq : List (ℤ × Form) := [(-3994450967482470,TerminalTransportLossRowTable.r12.form),(mw3,TerminalTransportLossRowTable.r13.form),(mw2,TerminalTransportLossRowTable.r14.form),(2485436157544648,TerminalTransportLossRowTable.r15.form),(488210673803413,TerminalTransportLossRowTable.r16.form),(44382788527583,TerminalTransportLossRowTable.r17.form),(754507404968911,TerminalTransportLossRowTable.r20.form),(216,TerminalTransportLossRowTable.r23.form)]
private theorem b1w_scan_active7 : scanOk active7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active7 : valid rows active7 b1w = true := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    11077726829822433835 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active7, b1w_valid_active7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,91457243883398112),(1,22978862685564584),(2,55670539240115496),(3,2839156812273080),(4,-76693557275123112),(7,10296820189715603),(8,2485439356138249),(9,mw4),(10,4260753181951284),(11,6036067007764319)]
private def b0wq : List (ℤ × Form) := [(91457243883398112,TerminalTransportLossRowTable.r0.form),(22978862685564584,TerminalTransportLossRowTable.r1.form),(55670539240115496,TerminalTransportLossRowTable.r2.form),(2839156812273080,TerminalTransportLossRowTable.r3.form),(-76693557275123112,TerminalTransportLossRowTable.r4.form),(10296820189715603,TerminalTransportLossRowTable.r7.form),(2485439356138249,TerminalTransportLossRowTable.r8.form),(mw4,TerminalTransportLossRowTable.r9.form),(4260753181951284,TerminalTransportLossRowTable.r10.form),(6036067007764319,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,-31955648864634630),(13,mw5),(14,mw4),(15,19883514849105992),(16,3905690416788677),(17,355062765162607),(19,mw5)]
private def b1wq : List (ℤ × Form) := [(-31955648864634630,TerminalTransportLossRowTable.r12.form),(mw5,TerminalTransportLossRowTable.r13.form),(mw4,TerminalTransportLossRowTable.r14.form),(19883514849105992,TerminalTransportLossRowTable.r15.form),(3905690416788677,TerminalTransportLossRowTable.r16.form),(355062765162607,TerminalTransportLossRowTable.r17.form),(mw5,TerminalTransportLossRowTable.r19.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    84691248943936100627 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, wb0_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,91457243883398112),(1,22978862685564584),(2,55670539240115496),(3,2839156812273080),(4,-76693557275123112),(7,10296820189715603),(8,2485439356138249),(9,18463263788455564),(10,4260753181951284)]
private def b0wq : List (ℤ × Form) := [(91457243883398112,TerminalTransportLossRowTable.r0.form),(22978862685564584,TerminalTransportLossRowTable.r1.form),(55670539240115496,TerminalTransportLossRowTable.r2.form),(2839156812273080,TerminalTransportLossRowTable.r3.form),(-76693557275123112,TerminalTransportLossRowTable.r4.form),(10296820189715603,TerminalTransportLossRowTable.r7.form),(2485439356138249,TerminalTransportLossRowTable.r8.form),(18463263788455564,TerminalTransportLossRowTable.r9.form),(4260753181951284,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active9 : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active9 : valid rows active9 b0w = true := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).2
private def b1w : Weights := [(12,-31955648864634630),(13,mw5),(14,mw4),(15,19883514849105992),(16,3905690416788677),(17,355062765162607),(20,6036067007764319)]
private def b1wq : List (ℤ × Form) := [(-31955648864634630,TerminalTransportLossRowTable.r12.form),(mw5,TerminalTransportLossRowTable.r13.form),(mw4,TerminalTransportLossRowTable.r14.form),(19883514849105992,TerminalTransportLossRowTable.r15.form),(3905690416788677,TerminalTransportLossRowTable.r16.form),(355062765162607,TerminalTransportLossRowTable.r17.form),(6036067007764319,TerminalTransportLossRowTable.r20.form)]
private theorem b1w_scan_active9 : scanOk active9 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active9 : valid rows active9 b1w = true := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    84691248943936100627 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active9, b1w_valid_active9, wb0_valid_active9⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,91458570225048864),(1,22980277591162904),(2,55692130301142552),(3,2837708516889224),(4,-76693458084621336),(7,10296806872472309),(8,2485436141631247),(9,mw6),(10,4260747671367852),(11,6036059201104457)]
private def b0wq : List (ℤ × Form) := [(91458570225048864,TerminalTransportLossRowTable.r0.form),(22980277591162904,TerminalTransportLossRowTable.r1.form),(55692130301142552,TerminalTransportLossRowTable.r2.form),(2837708516889224,TerminalTransportLossRowTable.r3.form),(-76693458084621336,TerminalTransportLossRowTable.r4.form),(10296806872472309,TerminalTransportLossRowTable.r7.form),(2485436141631247,TerminalTransportLossRowTable.r8.form),(mw6,TerminalTransportLossRowTable.r9.form),(4260747671367852,TerminalTransportLossRowTable.r10.form),(6036059201104457,TerminalTransportLossRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,-31955607535258890),(13,mw7),(14,mw6),(15,19883489133049976),(16,3905685365420531),(17,355062305947321),(19,mw7)]
private def b1wq : List (ℤ × Form) := [(-31955607535258890,TerminalTransportLossRowTable.r12.form),(mw7,TerminalTransportLossRowTable.r13.form),(mw6,TerminalTransportLossRowTable.r14.form),(19883489133049976,TerminalTransportLossRowTable.r15.form),(3905685365420531,TerminalTransportLossRowTable.r16.form),(355062305947321,TerminalTransportLossRowTable.r17.form),(mw7,TerminalTransportLossRowTable.r19.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    88621814028013092341 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, wb1_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,91458570225048864),(1,22980277591162904),(2,55692130301142552),(3,2837708516889224),(4,-76693458084621336),(7,10296806872472309),(8,2485436141631247),(9,18463239909260692),(10,4260747671367852)]
private def b0wq : List (ℤ × Form) := [(91458570225048864,TerminalTransportLossRowTable.r0.form),(22980277591162904,TerminalTransportLossRowTable.r1.form),(55692130301142552,TerminalTransportLossRowTable.r2.form),(2837708516889224,TerminalTransportLossRowTable.r3.form),(-76693458084621336,TerminalTransportLossRowTable.r4.form),(10296806872472309,TerminalTransportLossRowTable.r7.form),(2485436141631247,TerminalTransportLossRowTable.r8.form),(18463239909260692,TerminalTransportLossRowTable.r9.form),(4260747671367852,TerminalTransportLossRowTable.r10.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(12,-31955607535258890),(13,mw7),(14,mw6),(15,19883489133049976),(16,3905685365420531),(17,355062305947321),(20,6036059201104457)]
private def b1wq : List (ℤ × Form) := [(-31955607535258890,TerminalTransportLossRowTable.r12.form),(mw7,TerminalTransportLossRowTable.r13.form),(mw6,TerminalTransportLossRowTable.r14.form),(19883489133049976,TerminalTransportLossRowTable.r15.form),(3905685365420531,TerminalTransportLossRowTable.r16.form),(355062305947321,TerminalTransportLossRowTable.r17.form),(6036059201104457,TerminalTransportLossRowTable.r20.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    88621814028013092341 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11, wb1_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case11
end terminalTransportLoss
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLoss

-- merged module BetaKernelTerminalTransportLossRows
section Merged_BetaKernelTerminalTransportLossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss
open TerminalTransportLossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLoss.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLoss.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLoss.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLoss.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLoss.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLoss.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLoss.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLoss.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLoss.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLoss.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLoss.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLoss.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLoss.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLoss.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLoss.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLoss.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLoss.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((56 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((48 : ℚ) * ((x 17) + (x 19))) + ((7 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((8 : ℚ) * (x 7)) + ((-336 : ℚ) * (x 6)) + ((232 : ℚ) * (x 5)) + ((336 : ℚ) * (x 4))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLoss.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLoss.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLoss.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLoss.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLoss.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLoss.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLoss.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLoss.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLoss.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate23 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate24 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate25 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.terminalTransportLoss.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h
  · exact exclude_case0 x hx rows p h
  · exact exclude_case1 x hx rows p h
  · exact exclude_case2 x hx rows p h
  · exact exclude_case3 x hx rows p h
  · exact exclude_case4 x hx rows p h
  · exact exclude_case5 x hx rows p h
  · exact exclude_case6 x hx rows p h
  · exact exclude_case7 x hx rows p h
  · exact exclude_case8 x hx rows p h
  · exact exclude_case9 x hx rows p h
  · exact exclude_case10 x hx rows p h
  · exact exclude_case11 x hx rows p h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss

end Merged_BetaKernelTerminalTransportLossRows
