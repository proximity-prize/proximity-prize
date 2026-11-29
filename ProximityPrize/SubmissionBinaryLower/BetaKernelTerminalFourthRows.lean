import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalFourth
section Merged_BetaKernelTerminalFourth
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalFourthRowTable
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
def r8 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r9 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r10 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-2) z z)))), .eq⟩
def r17 : Row := ⟨(n 24 (n (-9) (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 4 (n (-2) z z) z) (n 4 z z)))), .le⟩
def r18 : Row := ⟨(n 200278016 (n 0 (n (-256) (n 128 (n (-64) z z) z) (n (-128) (n (-95) z z) z)) (n (-384) (n 0 (n (-160) z z) z) (n 128 z z))) (n 0 (n (-832) z z) (n 1024 (n (-224) (n 63 z z) z) (n (-64) z z)))), .le⟩
def r19 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r23 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r24 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r25 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r26 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end TerminalFourthRowTable
namespace terminalFourth
open TerminalFourthRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,21].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [20,22].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [21,22].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [20,23].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [21,23].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,24].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [21,24].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,25].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,25].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,26].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [21,26].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 494000372084800
def mw1 : ℤ := 247000186042400
def mw2 : ℤ := 617500465106000
def mw3 : ℤ := 123499933294144
def mw4 : ℤ := 61749966647072
def mw5 : ℤ := 154374916617680
def mw6 : ℤ := 988000737843776
def mw7 : ℤ := 494000368921888
def mw8 : ℤ := 1235000922304720
def mw9 : ℤ := 987999460027328
def mw10 : ℤ := 493999730013664
def mw11 : ℤ := 1234999325034160
def wb0 : Weights := [(24,32)]
def wb0q : List (ℤ × Form) := [(32,TerminalFourthRowTable.r24.form)]
theorem wb0_scan_active6 : scanOk active6 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active6 : valid rows active6 wb0 = true := (scan_valid_pairs rows active6 wb0 wb0q wb0_scan_active6).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows active6 wb0 wb0q wb0_scan_active6).2
theorem wb0_scan_active7 : scanOk active7 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active7 : valid rows active7 wb0 = true := (scan_valid_pairs rows active7 wb0 wb0q wb0_scan_active7).1
def wb1 : Weights := [(25,32)]
def wb1q : List (ℤ × Form) := [(32,TerminalFourthRowTable.r25.form)]
theorem wb1_scan_active8 : scanOk active8 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active8 : valid rows active8 wb1 = true := (scan_valid_pairs rows active8 wb1 wb1q wb1_scan_active8).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active8 wb1 wb1q wb1_scan_active8).2
theorem wb1_scan_active9 : scanOk active9 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active9 : valid rows active9 wb1 = true := (scan_valid_pairs rows active9 wb1 wb1q wb1_scan_active9).1
def wb2 : Weights := [(26,32)]
def wb2q : List (ℤ × Form) := [(32,TerminalFourthRowTable.r26.form)]
theorem wb2_scan_active10 : scanOk active10 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active10 : valid rows active10 wb2 = true := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).2
theorem wb2_scan_active11 : scanOk active11 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active11 : valid rows active11 wb2 = true := (scan_valid_pairs rows active11 wb2 wb2q wb2_scan_active11).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,47936),(2,371840),(4,27392),(6,-130112),(7,78752),(8,6848),(9,3424),(10,8560),(11,3424)]
private def b0wq : List (ℤ × Form) := [(47936,TerminalFourthRowTable.r1.form),(371840,TerminalFourthRowTable.r2.form),(27392,TerminalFourthRowTable.r4.form),(-130112,TerminalFourthRowTable.r6.form),(78752,TerminalFourthRowTable.r7.form),(6848,TerminalFourthRowTable.r8.form),(3424,TerminalFourthRowTable.r9.form),(8560,TerminalFourthRowTable.r10.form),(3424,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,3424),(13,-20544),(14,10165),(15,8560),(16,13696),(17,5136),(18,107),(19,192),(20,6848)]
private def b1wq : List (ℤ × Form) := [(3424,TerminalFourthRowTable.r12.form),(-20544,TerminalFourthRowTable.r13.form),(10165,TerminalFourthRowTable.r14.form),(8560,TerminalFourthRowTable.r15.form),(13696,TerminalFourthRowTable.r16.form),(5136,TerminalFourthRowTable.r17.form),(107,TerminalFourthRowTable.r18.form),(192,TerminalFourthRowTable.r19.form),(6848,TerminalFourthRowTable.r20.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    54830751056 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,47936),(2,371840),(4,27392),(6,-130112),(7,78752),(8,6848),(9,3424),(10,15408),(11,3424)]
private def b0wq : List (ℤ × Form) := [(47936,TerminalFourthRowTable.r1.form),(371840,TerminalFourthRowTable.r2.form),(27392,TerminalFourthRowTable.r4.form),(-130112,TerminalFourthRowTable.r6.form),(78752,TerminalFourthRowTable.r7.form),(6848,TerminalFourthRowTable.r8.form),(3424,TerminalFourthRowTable.r9.form),(15408,TerminalFourthRowTable.r10.form),(3424,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(13,-20544),(14,10165),(15,8560),(16,13696),(17,5136),(18,107),(19,192),(21,3424)]
private def b1wq : List (ℤ × Form) := [(-20544,TerminalFourthRowTable.r13.form),(10165,TerminalFourthRowTable.r14.form),(8560,TerminalFourthRowTable.r15.form),(13696,TerminalFourthRowTable.r16.form),(5136,TerminalFourthRowTable.r17.form),(107,TerminalFourthRowTable.r18.form),(192,TerminalFourthRowTable.r19.form),(3424,TerminalFourthRowTable.r21.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    54830751056 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,23744),(2,185600),(4,13760),(5,96),(6,-64640),(7,39104),(8,3392),(9,1696),(10,4240),(11,1696)]
private def b0wq : List (ℤ × Form) := [(23744,TerminalFourthRowTable.r1.form),(185600,TerminalFourthRowTable.r2.form),(13760,TerminalFourthRowTable.r4.form),(96,TerminalFourthRowTable.r5.form),(-64640,TerminalFourthRowTable.r6.form),(39104,TerminalFourthRowTable.r7.form),(3392,TerminalFourthRowTable.r8.form),(1696,TerminalFourthRowTable.r9.form),(4240,TerminalFourthRowTable.r10.form),(1696,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(12,1696),(13,-10176),(14,5035),(15,4240),(16,6784),(17,2544),(18,53),(20,3392),(22,96)]
private def b1wq : List (ℤ × Form) := [(1696,TerminalFourthRowTable.r12.form),(-10176,TerminalFourthRowTable.r13.form),(5035,TerminalFourthRowTable.r14.form),(4240,TerminalFourthRowTable.r15.form),(6784,TerminalFourthRowTable.r16.form),(2544,TerminalFourthRowTable.r17.form),(53,TerminalFourthRowTable.r18.form),(3392,TerminalFourthRowTable.r20.form),(96,TerminalFourthRowTable.r22.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    27431302256 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,23744),(2,185600),(4,13760),(5,96),(6,-64640),(7,39104),(8,3392),(9,1696),(10,7632),(11,1696)]
private def b0wq : List (ℤ × Form) := [(23744,TerminalFourthRowTable.r1.form),(185600,TerminalFourthRowTable.r2.form),(13760,TerminalFourthRowTable.r4.form),(96,TerminalFourthRowTable.r5.form),(-64640,TerminalFourthRowTable.r6.form),(39104,TerminalFourthRowTable.r7.form),(3392,TerminalFourthRowTable.r8.form),(1696,TerminalFourthRowTable.r9.form),(7632,TerminalFourthRowTable.r10.form),(1696,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active3 : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3 : valid rows active3 b0w = true := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).2
private def b1w : Weights := [(13,-10176),(14,5035),(15,4240),(16,6784),(17,2544),(18,53),(21,1696),(22,96)]
private def b1wq : List (ℤ × Form) := [(-10176,TerminalFourthRowTable.r13.form),(5035,TerminalFourthRowTable.r14.form),(4240,TerminalFourthRowTable.r15.form),(6784,TerminalFourthRowTable.r16.form),(2544,TerminalFourthRowTable.r17.form),(53,TerminalFourthRowTable.r18.form),(1696,TerminalFourthRowTable.r21.form),(96,TerminalFourthRowTable.r22.form)]
private theorem b1w_scan_active3 : scanOk active3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3 : valid rows active3 b1w = true := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    27431302256 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3, b1w_valid_active3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,7213722143256320),(1,2863953677508608),(2,2559708119781056),(3,988100396690176),(5,-5681004278975200),(6,1976001488339200),(8,mw0),(9,mw1),(10,mw2),(11,mw1)]
private def b0wq : List (ℤ × Form) := [(7213722143256320,TerminalFourthRowTable.r0.form),(2863953677508608,TerminalFourthRowTable.r1.form),(2559708119781056,TerminalFourthRowTable.r2.form),(988100396690176,TerminalFourthRowTable.r3.form),(-5681004278975200,TerminalFourthRowTable.r5.form),(1976001488339200,TerminalFourthRowTable.r6.form),(mw0,TerminalFourthRowTable.r8.form),(mw1,TerminalFourthRowTable.r9.form),(mw2,TerminalFourthRowTable.r10.form),(mw1,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active4 : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4 : valid rows active4 b0w = true := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).2
private def b1w : Weights := [(12,mw1),(13,-1482001116254400),(14,733281802313375),(15,mw2),(16,988000744169600),(17,370500279063600),(18,7718755813825),(20,mw0),(23,32)]
private def b1wq : List (ℤ × Form) := [(mw1,TerminalFourthRowTable.r12.form),(-1482001116254400,TerminalFourthRowTable.r13.form),(733281802313375,TerminalFourthRowTable.r14.form),(mw2,TerminalFourthRowTable.r15.form),(988000744169600,TerminalFourthRowTable.r16.form),(370500279063600,TerminalFourthRowTable.r17.form),(7718755813825,TerminalFourthRowTable.r18.form),(mw0,TerminalFourthRowTable.r20.form),(32,TerminalFourthRowTable.r23.form)]
private theorem b1w_scan_active4 : scanOk active4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4 : valid rows active4 b1w = true := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    14081123184288695792 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4, b1w_valid_active4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,7213722143256320),(1,2863953677508608),(2,2559708119781056),(3,988100396690176),(5,-5681004278975200),(6,1976001488339200),(8,mw0),(9,mw1),(10,1111500837190800),(11,mw1)]
private def b0wq : List (ℤ × Form) := [(7213722143256320,TerminalFourthRowTable.r0.form),(2863953677508608,TerminalFourthRowTable.r1.form),(2559708119781056,TerminalFourthRowTable.r2.form),(988100396690176,TerminalFourthRowTable.r3.form),(-5681004278975200,TerminalFourthRowTable.r5.form),(1976001488339200,TerminalFourthRowTable.r6.form),(mw0,TerminalFourthRowTable.r8.form),(mw1,TerminalFourthRowTable.r9.form),(1111500837190800,TerminalFourthRowTable.r10.form),(mw1,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active5 : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5 : valid rows active5 b0w = true := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).2
private def b1w : Weights := [(13,-1482001116254400),(14,733281802313375),(15,mw2),(16,988000744169600),(17,370500279063600),(18,7718755813825),(21,mw1),(23,32)]
private def b1wq : List (ℤ × Form) := [(-1482001116254400,TerminalFourthRowTable.r13.form),(733281802313375,TerminalFourthRowTable.r14.form),(mw2,TerminalFourthRowTable.r15.form),(988000744169600,TerminalFourthRowTable.r16.form),(370500279063600,TerminalFourthRowTable.r17.form),(7718755813825,TerminalFourthRowTable.r18.form),(mw1,TerminalFourthRowTable.r21.form),(32,TerminalFourthRowTable.r23.form)]
private theorem b1w_scan_active5 : scanOk active5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5 : valid rows active5 b1w = true := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    14081123184288695792 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5, b1w_valid_active5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,1803454955716896),(1,716014245678304),(2,640407626970048),(3,247051531971424),(5,-1420249232882656),(6,493999733176576),(8,mw3),(9,mw4),(10,mw5),(11,mw4)]
private def b0wq : List (ℤ × Form) := [(1803454955716896,TerminalFourthRowTable.r0.form),(716014245678304,TerminalFourthRowTable.r1.form),(640407626970048,TerminalFourthRowTable.r2.form),(247051531971424,TerminalFourthRowTable.r3.form),(-1420249232882656,TerminalFourthRowTable.r5.form),(493999733176576,TerminalFourthRowTable.r6.form),(mw3,TerminalFourthRowTable.r8.form),(mw4,TerminalFourthRowTable.r9.form),(mw5,TerminalFourthRowTable.r10.form),(mw4,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active6 : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6 : valid rows active6 b0w = true := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).2
private def b1w : Weights := [(12,mw4),(13,-370499799882432),(14,183320213483495),(15,mw5),(16,246999866588288),(17,92624949970608),(18,1929686457721),(20,mw3)]
private def b1wq : List (ℤ × Form) := [(mw4,TerminalFourthRowTable.r12.form),(-370499799882432,TerminalFourthRowTable.r13.form),(183320213483495,TerminalFourthRowTable.r14.form),(mw5,TerminalFourthRowTable.r15.form),(246999866588288,TerminalFourthRowTable.r16.form),(92624949970608,TerminalFourthRowTable.r17.form),(1929686457721,TerminalFourthRowTable.r18.form),(mw3,TerminalFourthRowTable.r20.form)]
private theorem b1w_scan_active6 : scanOk active6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6 : valid rows active6 b1w = true := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    3592263972072747312 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6, b1w_valid_active6, wb0_valid_active6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,1803454955716896),(1,716014245678304),(2,640407626970048),(3,247051531971424),(5,-1420249232882656),(6,493999733176576),(8,mw3),(9,mw4),(10,277874849911824),(11,mw4)]
private def b0wq : List (ℤ × Form) := [(1803454955716896,TerminalFourthRowTable.r0.form),(716014245678304,TerminalFourthRowTable.r1.form),(640407626970048,TerminalFourthRowTable.r2.form),(247051531971424,TerminalFourthRowTable.r3.form),(-1420249232882656,TerminalFourthRowTable.r5.form),(493999733176576,TerminalFourthRowTable.r6.form),(mw3,TerminalFourthRowTable.r8.form),(mw4,TerminalFourthRowTable.r9.form),(277874849911824,TerminalFourthRowTable.r10.form),(mw4,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active7 : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active7 : valid rows active7 b0w = true := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).2
private def b1w : Weights := [(13,-370499799882432),(14,183320213483495),(15,mw5),(16,246999866588288),(17,92624949970608),(18,1929686457721),(21,mw4)]
private def b1wq : List (ℤ × Form) := [(-370499799882432,TerminalFourthRowTable.r13.form),(183320213483495,TerminalFourthRowTable.r14.form),(mw5,TerminalFourthRowTable.r15.form),(246999866588288,TerminalFourthRowTable.r16.form),(92624949970608,TerminalFourthRowTable.r17.form),(1929686457721,TerminalFourthRowTable.r18.form),(mw4,TerminalFourthRowTable.r21.form)]
private theorem b1w_scan_active7 : scanOk active7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active7 : valid rows active7 b1w = true := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    3592263972072747312 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active7, b1w_valid_active7, wb0_valid_active7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,14427444194142336),(1,5727907318345856),(2,5119416206783424),(3,1976200780728704),(5,-11362008485203424),(6,3952002951375104),(8,mw6),(9,mw7),(10,mw8),(11,mw7)]
private def b0wq : List (ℤ × Form) := [(14427444194142336,TerminalFourthRowTable.r0.form),(5727907318345856,TerminalFourthRowTable.r1.form),(5119416206783424,TerminalFourthRowTable.r2.form),(1976200780728704,TerminalFourthRowTable.r3.form),(-11362008485203424,TerminalFourthRowTable.r5.form),(3952002951375104,TerminalFourthRowTable.r6.form),(mw6,TerminalFourthRowTable.r8.form),(mw7,TerminalFourthRowTable.r9.form),(mw8,TerminalFourthRowTable.r10.form),(mw7,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,mw7),(13,-2964002213531328),(14,1466563595236855),(15,mw8),(16,1976001475687552),(17,741000553382832),(18,15437511528809),(20,mw6)]
private def b1wq : List (ℤ × Form) := [(mw7,TerminalFourthRowTable.r12.form),(-2964002213531328,TerminalFourthRowTable.r13.form),(1466563595236855,TerminalFourthRowTable.r14.form),(mw8,TerminalFourthRowTable.r15.form),(1976001475687552,TerminalFourthRowTable.r16.form),(741000553382832,TerminalFourthRowTable.r17.form),(15437511528809,TerminalFourthRowTable.r18.form),(mw6,TerminalFourthRowTable.r20.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    28162246178104909680 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, wb1_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,14427444194142336),(1,5727907318345856),(2,5119416206783424),(3,1976200780728704),(5,-11362008485203424),(6,3952002951375104),(8,mw6),(9,mw7),(10,2223001660148496),(11,mw7)]
private def b0wq : List (ℤ × Form) := [(14427444194142336,TerminalFourthRowTable.r0.form),(5727907318345856,TerminalFourthRowTable.r1.form),(5119416206783424,TerminalFourthRowTable.r2.form),(1976200780728704,TerminalFourthRowTable.r3.form),(-11362008485203424,TerminalFourthRowTable.r5.form),(3952002951375104,TerminalFourthRowTable.r6.form),(mw6,TerminalFourthRowTable.r8.form),(mw7,TerminalFourthRowTable.r9.form),(2223001660148496,TerminalFourthRowTable.r10.form),(mw7,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active9 : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active9 : valid rows active9 b0w = true := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).2
private def b1w : Weights := [(13,-2964002213531328),(14,1466563595236855),(15,mw8),(16,1976001475687552),(17,741000553382832),(18,15437511528809),(21,mw7)]
private def b1wq : List (ℤ × Form) := [(-2964002213531328,TerminalFourthRowTable.r13.form),(1466563595236855,TerminalFourthRowTable.r14.form),(mw8,TerminalFourthRowTable.r15.form),(1976001475687552,TerminalFourthRowTable.r16.form),(741000553382832,TerminalFourthRowTable.r17.form),(15437511528809,TerminalFourthRowTable.r18.form),(mw7,TerminalFourthRowTable.r21.form)]
private theorem b1w_scan_active9 : scanOk active9 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active9 : valid rows active9 b1w = true := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    28162246178104909680 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active9, b1w_valid_active9, wb1_valid_active9⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,14427639553364864),(1,5728113928755072),(2,5123260982981696),(3,1976412243119744),(5,-11361993790314272),(6,3951997840109312),(8,mw9),(9,mw10),(10,mw11),(11,mw10)]
private def b0wq : List (ℤ × Form) := [(14427639553364864,TerminalFourthRowTable.r0.form),(5728113928755072,TerminalFourthRowTable.r1.form),(5123260982981696,TerminalFourthRowTable.r2.form),(1976412243119744,TerminalFourthRowTable.r3.form),(-11361993790314272,TerminalFourthRowTable.r5.form),(3951997840109312,TerminalFourthRowTable.r6.form),(mw9,TerminalFourthRowTable.r8.form),(mw10,TerminalFourthRowTable.r9.form),(mw11,TerminalFourthRowTable.r10.form),(mw10,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,mw10),(13,-2963998380081984),(14,1466561698478065),(15,mw11),(16,1975998920054656),(17,740999595020496),(18,15437491562927),(20,mw9)]
private def b1wq : List (ℤ × Form) := [(mw10,TerminalFourthRowTable.r12.form),(-2963998380081984,TerminalFourthRowTable.r13.form),(1466561698478065,TerminalFourthRowTable.r14.form),(mw11,TerminalFourthRowTable.r15.form),(1975998920054656,TerminalFourthRowTable.r16.form),(740999595020496,TerminalFourthRowTable.r17.form),(15437491562927,TerminalFourthRowTable.r18.form),(mw9,TerminalFourthRowTable.r20.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    28738111586109496592 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, wb2_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,14427639553364864),(1,5728113928755072),(2,5123260982981696),(3,1976412243119744),(5,-11361993790314272),(6,3951997840109312),(8,mw9),(9,mw10),(10,2222998785061488),(11,mw10)]
private def b0wq : List (ℤ × Form) := [(14427639553364864,TerminalFourthRowTable.r0.form),(5728113928755072,TerminalFourthRowTable.r1.form),(5123260982981696,TerminalFourthRowTable.r2.form),(1976412243119744,TerminalFourthRowTable.r3.form),(-11361993790314272,TerminalFourthRowTable.r5.form),(3951997840109312,TerminalFourthRowTable.r6.form),(mw9,TerminalFourthRowTable.r8.form),(mw10,TerminalFourthRowTable.r9.form),(2222998785061488,TerminalFourthRowTable.r10.form),(mw10,TerminalFourthRowTable.r11.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(13,-2963998380081984),(14,1466561698478065),(15,mw11),(16,1975998920054656),(17,740999595020496),(18,15437491562927),(21,mw10)]
private def b1wq : List (ℤ × Form) := [(-2963998380081984,TerminalFourthRowTable.r13.form),(1466561698478065,TerminalFourthRowTable.r14.form),(mw11,TerminalFourthRowTable.r15.form),(1975998920054656,TerminalFourthRowTable.r16.form),(740999595020496,TerminalFourthRowTable.r17.form),(15437491562927,TerminalFourthRowTable.r18.form),(mw10,TerminalFourthRowTable.r21.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    28738111586109496592 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11, wb2_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case11
end terminalFourth
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalFourth

-- merged module BetaKernelTerminalFourthRows
section Merged_BetaKernelTerminalFourthRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalFourth
open TerminalFourthRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalFourth.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalFourth.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalFourth.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalFourth.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalFourth.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalFourth.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalFourth.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalFourth.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalFourth.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalFourth.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalFourth.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalFourth.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalFourth.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalFourth.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalFourth.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalFourth.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalFourth.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalFourth.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) + ((4 : ℚ) * (x 6))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (x 4)) ≤ (((((x 10) / (2 : ℚ)) - ((x 17) + (x 19))) + (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 4)) + ((3 : ℚ) * (x 5)) + (-(x 7)) + ((-6 : ℚ) * (x 6))) / (2 : ℚ))) + ((3 : ℚ) * (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 4)) + ((3 : ℚ) * (x 5)) + (-(x 7)) + ((-6 : ℚ) * (x 6))) / (2 : ℚ))) + (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (x 3))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalFourth.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalFourth.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalFourth.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalFourth.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalFourth.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalFourth

end Merged_BetaKernelTerminalFourthRows
