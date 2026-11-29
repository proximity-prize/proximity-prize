import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLog
section Merged_BetaKernelTerminalTransportLog
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLogRowTable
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
def r18 : Row := ⟨(n 24117248 (n 0 (n 0 (n 16 z z) (n (-16) (n (-31) z z) z)) (n (-112) (n 0 (n (-24) z z) z) (n 16 z z))) (n 0 (n (-112) z z) (n 112 (n (-24) (n 7 z z) z) z))), .le⟩
def r19 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r20 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 z z)) (n 0 (n 0 (n 4 z z) z) (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r23 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r24 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r25 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r26 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end TerminalTransportLogRowTable
namespace terminalTransportLog
open TerminalTransportLogRowTable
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
def mw0 : ℤ := 3550627674359500
def mw1 : ℤ := 1420251069743800
def mw2 : ℤ := 710125534871900
def mw3 : ℤ := 80695979141060
def mw4 : ℤ := 32278391656424
def mw5 : ℤ := 16139195828212
def mw6 : ℤ := 7101255303252140
def mw7 : ℤ := 2840502121300856
def mw8 : ℤ := 1420251060650428
def mw9 : ℤ := 7101246118946420
def mw10 : ℤ := 2840498447578568
def mw11 : ℤ := 1420249223789284
def wb0 : Weights := [(24,8)]
def wb0q : List (ℤ × Form) := [(8,TerminalTransportLogRowTable.r24.form)]
theorem wb0_scan_active6 : scanOk active6 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active6 : valid rows active6 wb0 = true := (scan_valid_pairs rows active6 wb0 wb0q wb0_scan_active6).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows active6 wb0 wb0q wb0_scan_active6).2
theorem wb0_scan_active7 : scanOk active7 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active7 : valid rows active7 wb0 = true := (scan_valid_pairs rows active7 wb0 wb0q wb0_scan_active7).1
def wb1 : Weights := [(25,88)]
def wb1q : List (ℤ × Form) := [(88,TerminalTransportLogRowTable.r25.form)]
theorem wb1_scan_active8 : scanOk active8 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active8 : valid rows active8 wb1 = true := (scan_valid_pairs rows active8 wb1 wb1q wb1_scan_active8).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active8 wb1 wb1q wb1_scan_active8).2
theorem wb1_scan_active9 : scanOk active9 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active9 : valid rows active9 wb1 = true := (scan_valid_pairs rows active9 wb1 wb1q wb1_scan_active9).1
def wb2 : Weights := [(26,88)]
def wb2q : List (ℤ × Form) := [(88,TerminalTransportLogRowTable.r26.form)]
theorem wb2_scan_active10 : scanOk active10 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active10 : valid rows active10 wb2 = true := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows active10 wb2 wb2q wb2_scan_active10).2
theorem wb2_scan_active11 : scanOk active11 rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_active11 : valid rows active11 wb2 = true := (scan_valid_pairs rows active11 wb2 wb2q wb2_scan_active11).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,57408),(4,5136),(6,-18832),(7,9416),(8,1284),(10,2140),(11,856)]
private def b0wq : List (ℤ × Form) := [(57408,TerminalTransportLogRowTable.r2.form),(5136,TerminalTransportLogRowTable.r4.form),(-18832,TerminalTransportLogRowTable.r6.form),(9416,TerminalTransportLogRowTable.r7.form),(1284,TerminalTransportLogRowTable.r8.form),(2140,TerminalTransportLogRowTable.r10.form),(856,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,428),(13,-2568),(14,3317),(15,2140),(16,1712),(17,428),(18,107),(19,32),(20,856)]
private def b1wq : List (ℤ × Form) := [(428,TerminalTransportLogRowTable.r12.form),(-2568,TerminalTransportLogRowTable.r13.form),(3317,TerminalTransportLogRowTable.r14.form),(2140,TerminalTransportLogRowTable.r15.form),(1712,TerminalTransportLogRowTable.r16.form),(428,TerminalTransportLogRowTable.r17.form),(107,TerminalTransportLogRowTable.r18.form),(32,TerminalTransportLogRowTable.r19.form),(856,TerminalTransportLogRowTable.r20.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    9739262368 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,57408),(4,5136),(6,-18832),(7,9416),(8,1284),(9,856),(10,2140),(11,856)]
private def b0wq : List (ℤ × Form) := [(57408,TerminalTransportLogRowTable.r2.form),(5136,TerminalTransportLogRowTable.r4.form),(-18832,TerminalTransportLogRowTable.r6.form),(9416,TerminalTransportLogRowTable.r7.form),(1284,TerminalTransportLogRowTable.r8.form),(856,TerminalTransportLogRowTable.r9.form),(2140,TerminalTransportLogRowTable.r10.form),(856,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(13,-2568),(14,3317),(15,2140),(16,1712),(17,428),(18,107),(19,32),(21,428)]
private def b1wq : List (ℤ × Form) := [(-2568,TerminalTransportLogRowTable.r13.form),(3317,TerminalTransportLogRowTable.r14.form),(2140,TerminalTransportLogRowTable.r15.form),(1712,TerminalTransportLogRowTable.r16.form),(428,TerminalTransportLogRowTable.r17.form),(107,TerminalTransportLogRowTable.r18.form),(32,TerminalTransportLogRowTable.r19.form),(428,TerminalTransportLogRowTable.r21.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    9739262368 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,28672),(4,2576),(5,16),(6,-9360),(7,4680),(8,636),(10,1060),(11,424)]
private def b0wq : List (ℤ × Form) := [(28672,TerminalTransportLogRowTable.r2.form),(2576,TerminalTransportLogRowTable.r4.form),(16,TerminalTransportLogRowTable.r5.form),(-9360,TerminalTransportLogRowTable.r6.form),(4680,TerminalTransportLogRowTable.r7.form),(636,TerminalTransportLogRowTable.r8.form),(1060,TerminalTransportLogRowTable.r10.form),(424,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(12,212),(13,-1272),(14,1643),(15,1060),(16,848),(17,212),(18,53),(20,424),(22,16)]
private def b1wq : List (ℤ × Form) := [(212,TerminalTransportLogRowTable.r12.form),(-1272,TerminalTransportLogRowTable.r13.form),(1643,TerminalTransportLogRowTable.r14.form),(1060,TerminalTransportLogRowTable.r15.form),(848,TerminalTransportLogRowTable.r16.form),(212,TerminalTransportLogRowTable.r17.form),(53,TerminalTransportLogRowTable.r18.form),(424,TerminalTransportLogRowTable.r20.form),(16,TerminalTransportLogRowTable.r22.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    4869478144 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,28672),(4,2576),(5,16),(6,-9360),(7,4680),(8,636),(9,424),(10,1060),(11,424)]
private def b0wq : List (ℤ × Form) := [(28672,TerminalTransportLogRowTable.r2.form),(2576,TerminalTransportLogRowTable.r4.form),(16,TerminalTransportLogRowTable.r5.form),(-9360,TerminalTransportLogRowTable.r6.form),(4680,TerminalTransportLogRowTable.r7.form),(636,TerminalTransportLogRowTable.r8.form),(424,TerminalTransportLogRowTable.r9.form),(1060,TerminalTransportLogRowTable.r10.form),(424,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active3 : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3 : valid rows active3 b0w = true := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).2
private def b1w : Weights := [(13,-1272),(14,1643),(15,1060),(16,848),(17,212),(18,53),(21,212),(22,16)]
private def b1wq : List (ℤ × Form) := [(-1272,TerminalTransportLogRowTable.r13.form),(1643,TerminalTransportLogRowTable.r14.form),(1060,TerminalTransportLogRowTable.r15.form),(848,TerminalTransportLogRowTable.r16.form),(212,TerminalTransportLogRowTable.r17.form),(53,TerminalTransportLogRowTable.r18.form),(212,TerminalTransportLogRowTable.r21.form),(16,TerminalTransportLogRowTable.r22.form)]
private theorem b1w_scan_active3 : scanOk active3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3 : valid rows active3 b1w = true := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    4869478144 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3, b1w_valid_active3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,23048738312506080),(1,1577367869067472),(2,5186695934079904),(3,2840776183919184),(5,-15622761767181800),(8,2130376604615700),(10,mw0),(11,mw1)]
private def b0wq : List (ℤ × Form) := [(23048738312506080,TerminalTransportLogRowTable.r0.form),(1577367869067472,TerminalTransportLogRowTable.r1.form),(5186695934079904,TerminalTransportLogRowTable.r2.form),(2840776183919184,TerminalTransportLogRowTable.r3.form),(-15622761767181800,TerminalTransportLogRowTable.r5.form),(2130376604615700,TerminalTransportLogRowTable.r8.form),(mw0,TerminalTransportLogRowTable.r10.form),(mw1,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active4 : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4 : valid rows active4 b0w = true := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).2
private def b1w : Weights := [(12,mw2),(13,-4260753209231400),(14,5503472895257225),(15,mw0),(16,2840502139487600),(17,mw2),(18,177531383717975),(20,mw1),(23,88)]
private def b1wq : List (ℤ × Form) := [(mw2,TerminalTransportLogRowTable.r12.form),(-4260753209231400,TerminalTransportLogRowTable.r13.form),(5503472895257225,TerminalTransportLogRowTable.r14.form),(mw0,TerminalTransportLogRowTable.r15.form),(2840502139487600,TerminalTransportLogRowTable.r16.form),(mw2,TerminalTransportLogRowTable.r17.form),(177531383717975,TerminalTransportLogRowTable.r18.form),(mw1,TerminalTransportLogRowTable.r20.form),(88,TerminalTransportLogRowTable.r23.form)]
private theorem b1w_scan_active4 : scanOk active4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4 : valid rows active4 b1w = true := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    69073823242195664128 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4, b1w_valid_active4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,23048738312506080),(1,1577367869067472),(2,5186695934079904),(3,2840776183919184),(5,-15622761767181800),(8,2130376604615700),(9,mw1),(10,mw0),(11,mw1)]
private def b0wq : List (ℤ × Form) := [(23048738312506080,TerminalTransportLogRowTable.r0.form),(1577367869067472,TerminalTransportLogRowTable.r1.form),(5186695934079904,TerminalTransportLogRowTable.r2.form),(2840776183919184,TerminalTransportLogRowTable.r3.form),(-15622761767181800,TerminalTransportLogRowTable.r5.form),(2130376604615700,TerminalTransportLogRowTable.r8.form),(mw1,TerminalTransportLogRowTable.r9.form),(mw0,TerminalTransportLogRowTable.r10.form),(mw1,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active5 : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5 : valid rows active5 b0w = true := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).2
private def b1w : Weights := [(13,-4260753209231400),(14,5503472895257225),(15,mw0),(16,2840502139487600),(17,mw2),(18,177531383717975),(21,mw2),(23,88)]
private def b1wq : List (ℤ × Form) := [(-4260753209231400,TerminalTransportLogRowTable.r13.form),(5503472895257225,TerminalTransportLogRowTable.r14.form),(mw0,TerminalTransportLogRowTable.r15.form),(2840502139487600,TerminalTransportLogRowTable.r16.form),(mw2,TerminalTransportLogRowTable.r17.form),(177531383717975,TerminalTransportLogRowTable.r18.form),(mw2,TerminalTransportLogRowTable.r21.form),(88,TerminalTransportLogRowTable.r23.form)]
private theorem b1w_scan_active5 : scanOk active5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5 : valid rows active5 b1w = true := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    69073823242195664128 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5, b1w_valid_active5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,523840972239400),(1,35855911465000),(2,117999656755872),(3,64569699658632),(5,-355062308220664),(8,48417587484636),(10,mw3),(11,mw4)]
private def b0wq : List (ℤ × Form) := [(523840972239400,TerminalTransportLogRowTable.r0.form),(35855911465000,TerminalTransportLogRowTable.r1.form),(117999656755872,TerminalTransportLogRowTable.r2.form),(64569699658632,TerminalTransportLogRowTable.r3.form),(-355062308220664,TerminalTransportLogRowTable.r5.form),(48417587484636,TerminalTransportLogRowTable.r8.form),(mw3,TerminalTransportLogRowTable.r10.form),(mw4,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active6 : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6 : valid rows active6 b0w = true := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).2
private def b1w : Weights := [(12,mw5),(13,-96835174969272),(14,125078767668643),(15,mw3),(16,64556783312848),(17,mw5),(18,4034798957053),(20,mw4)]
private def b1wq : List (ℤ × Form) := [(mw5,TerminalTransportLogRowTable.r12.form),(-96835174969272,TerminalTransportLogRowTable.r13.form),(125078767668643,TerminalTransportLogRowTable.r14.form),(mw3,TerminalTransportLogRowTable.r15.form),(64556783312848,TerminalTransportLogRowTable.r16.form),(mw5,TerminalTransportLogRowTable.r17.form),(4034798957053,TerminalTransportLogRowTable.r18.form),(mw4,TerminalTransportLogRowTable.r20.form)]
private theorem b1w_scan_active6 : scanOk active6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6 : valid rows active6 b1w = true := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    1587854521011801264 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6, b1w_valid_active6, wb0_valid_active6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,523840972239400),(1,35855911465000),(2,117999656755872),(3,64569699658632),(5,-355062308220664),(8,48417587484636),(9,mw4),(10,mw3),(11,mw4)]
private def b0wq : List (ℤ × Form) := [(523840972239400,TerminalTransportLogRowTable.r0.form),(35855911465000,TerminalTransportLogRowTable.r1.form),(117999656755872,TerminalTransportLogRowTable.r2.form),(64569699658632,TerminalTransportLogRowTable.r3.form),(-355062308220664,TerminalTransportLogRowTable.r5.form),(48417587484636,TerminalTransportLogRowTable.r8.form),(mw4,TerminalTransportLogRowTable.r9.form),(mw3,TerminalTransportLogRowTable.r10.form),(mw4,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active7 : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active7 : valid rows active7 b0w = true := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).2
private def b1w : Weights := [(13,-96835174969272),(14,125078767668643),(15,mw3),(16,64556783312848),(17,mw5),(18,4034798957053),(21,mw5)]
private def b1wq : List (ℤ × Form) := [(-96835174969272,TerminalTransportLogRowTable.r13.form),(125078767668643,TerminalTransportLogRowTable.r14.form),(mw3,TerminalTransportLogRowTable.r15.form),(64556783312848,TerminalTransportLogRowTable.r16.form),(mw5,TerminalTransportLogRowTable.r17.form),(4034798957053,TerminalTransportLogRowTable.r18.form),(mw5,TerminalTransportLogRowTable.r21.form)]
private theorem b1w_scan_active7 : scanOk active7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active7 : valid rows active7 b1w = true := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    1587854521011801264 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active7, b1w_valid_active7, wb0_valid_active7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,46097476329875968),(1,3154735717942960),(2,10373391801740256),(3,5681552331464880),(5,-31245523334309416),(8,4260753181951284),(10,mw6),(11,mw7)]
private def b0wq : List (ℤ × Form) := [(46097476329875968,TerminalTransportLogRowTable.r0.form),(3154735717942960,TerminalTransportLogRowTable.r1.form),(10373391801740256,TerminalTransportLogRowTable.r2.form),(5681552331464880,TerminalTransportLogRowTable.r3.form),(-31245523334309416,TerminalTransportLogRowTable.r5.form),(4260753181951284,TerminalTransportLogRowTable.r8.form),(mw6,TerminalTransportLogRowTable.r10.form),(mw7,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,mw8),(13,-8521506363902568),(14,11006945720040817),(15,mw6),(16,5681004242601712),(17,mw8),(18,355062765162607),(20,mw7)]
private def b1wq : List (ℤ × Form) := [(mw8,TerminalTransportLogRowTable.r12.form),(-8521506363902568,TerminalTransportLogRowTable.r13.form),(11006945720040817,TerminalTransportLogRowTable.r14.form),(mw6,TerminalTransportLogRowTable.r15.form),(5681004242601712,TerminalTransportLogRowTable.r16.form),(mw8,TerminalTransportLogRowTable.r17.form),(355062765162607,TerminalTransportLogRowTable.r18.form),(mw7,TerminalTransportLogRowTable.r20.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    138147645571941679104 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, wb1_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,46097476329875968),(1,3154735717942960),(2,10373391801740256),(3,5681552331464880),(5,-31245523334309416),(8,4260753181951284),(9,mw7),(10,mw6),(11,mw7)]
private def b0wq : List (ℤ × Form) := [(46097476329875968,TerminalTransportLogRowTable.r0.form),(3154735717942960,TerminalTransportLogRowTable.r1.form),(10373391801740256,TerminalTransportLogRowTable.r2.form),(5681552331464880,TerminalTransportLogRowTable.r3.form),(-31245523334309416,TerminalTransportLogRowTable.r5.form),(4260753181951284,TerminalTransportLogRowTable.r8.form),(mw7,TerminalTransportLogRowTable.r9.form),(mw6,TerminalTransportLogRowTable.r10.form),(mw7,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active9 : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active9 : valid rows active9 b0w = true := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).2
private def b1w : Weights := [(13,-8521506363902568),(14,11006945720040817),(15,mw6),(16,5681004242601712),(17,mw8),(18,355062765162607),(21,mw8)]
private def b1wq : List (ℤ × Form) := [(-8521506363902568,TerminalTransportLogRowTable.r13.form),(11006945720040817,TerminalTransportLogRowTable.r14.form),(mw6,TerminalTransportLogRowTable.r15.form),(5681004242601712,TerminalTransportLogRowTable.r16.form),(mw8,TerminalTransportLogRowTable.r17.form),(355062765162607,TerminalTransportLogRowTable.r18.form),(mw8,TerminalTransportLogRowTable.r21.form)]
private theorem b1w_scan_active9 : scanOk active9 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active9 : valid rows active9 b1w = true := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (b0w ++ (b1w ++ (wb1)))
    (b0wq ++ (b1wq ++ (wb1q)))
    138147645571941679104 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active9, b1w_valid_active9, wb1_valid_active9⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb1q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,46098005261931008),(1,3155320188728016),(2,10383969728097184),(3,5682133533586128),(5,-31245482923364248),(8,4260747671367852),(10,mw9),(11,mw10)]
private def b0wq : List (ℤ × Form) := [(46098005261931008,TerminalTransportLogRowTable.r0.form),(3155320188728016,TerminalTransportLogRowTable.r1.form),(10383969728097184,TerminalTransportLogRowTable.r2.form),(5682133533586128,TerminalTransportLogRowTable.r3.form),(-31245482923364248,TerminalTransportLogRowTable.r5.form),(4260747671367852,TerminalTransportLogRowTable.r8.form),(mw9,TerminalTransportLogRowTable.r10.form),(mw10,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(12,mw11),(13,-8521495342735704),(14,11006931484366951),(15,mw9),(16,5680996895157136),(17,mw11),(18,355062305947321),(20,mw10)]
private def b1wq : List (ℤ × Form) := [(mw11,TerminalTransportLogRowTable.r12.form),(-8521495342735704,TerminalTransportLogRowTable.r13.form),(11006931484366951,TerminalTransportLogRowTable.r14.form),(mw9,TerminalTransportLogRowTable.r15.form),(5680996895157136,TerminalTransportLogRowTable.r16.form),(mw11,TerminalTransportLogRowTable.r17.form),(355062305947321,TerminalTransportLogRowTable.r18.form),(mw10,TerminalTransportLogRowTable.r20.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    139731196936588862080 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, wb2_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,46098005261931008),(1,3155320188728016),(2,10383969728097184),(3,5682133533586128),(5,-31245482923364248),(8,4260747671367852),(9,mw10),(10,mw9),(11,mw10)]
private def b0wq : List (ℤ × Form) := [(46098005261931008,TerminalTransportLogRowTable.r0.form),(3155320188728016,TerminalTransportLogRowTable.r1.form),(10383969728097184,TerminalTransportLogRowTable.r2.form),(5682133533586128,TerminalTransportLogRowTable.r3.form),(-31245482923364248,TerminalTransportLogRowTable.r5.form),(4260747671367852,TerminalTransportLogRowTable.r8.form),(mw10,TerminalTransportLogRowTable.r9.form),(mw9,TerminalTransportLogRowTable.r10.form),(mw10,TerminalTransportLogRowTable.r11.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(13,-8521495342735704),(14,11006931484366951),(15,mw9),(16,5680996895157136),(17,mw11),(18,355062305947321),(21,mw11)]
private def b1wq : List (ℤ × Form) := [(-8521495342735704,TerminalTransportLogRowTable.r13.form),(11006931484366951,TerminalTransportLogRowTable.r14.form),(mw9,TerminalTransportLogRowTable.r15.form),(5680996895157136,TerminalTransportLogRowTable.r16.form),(mw11,TerminalTransportLogRowTable.r17.form),(355062305947321,TerminalTransportLogRowTable.r18.form),(mw11,TerminalTransportLogRowTable.r21.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w ++ (wb2)))
    (b0wq ++ (b1wq ++ (wb2q)))
    139731196936588862080 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11, wb2_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb2q_eq])
    (by decide +kernel)
end case11
end terminalTransportLog
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLog

-- merged module BetaKernelTerminalTransportLogRows
section Merged_BetaKernelTerminalTransportLogRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog
open TerminalTransportLogRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLog.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLog.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLog.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLog.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLog.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLog.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLog.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLog.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLog.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLog.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLog.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLog.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLog.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLog.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLog.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLog.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLog.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLog.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (((x 10) / (2 : ℚ)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10)))) + (x 7) + ((7 : ℚ) * (x 6)) + ((-7 : ℚ) * (x 5)) + ((-7 : ℚ) * (x 4))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLog.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLog.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLog.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLog.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLog.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLog.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLog.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLog.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLog.Holds x 26 := by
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
def SecondPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportLog.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog

end Merged_BetaKernelTerminalTransportLogRows
