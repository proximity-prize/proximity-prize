import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportSmall
section Merged_BetaKernelTerminalTransportSmall
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportSmallRowTable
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
def r18 : Row := ⟨(n 33554432 (n 0 (n 0 (n 0 (n (-3) z z) z) (n (-24) (n (-22) z z) z)) (n (-144) (n 0 (n (-20) z z) z) (n 24 z z))) (n 0 (n (-184) z z) (n 208 (n (-40) (n 8 z z) z) (n (-16) z z)))), .le⟩
def r19 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r26 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r27 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r28 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r29 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
end TerminalTransportSmallRowTable
namespace terminalTransportSmall
open TerminalTransportSmallRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,22].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,23].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,21,24].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,22,24].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,23,24].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,21,25].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [20,22,25].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,23,25].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,24,25].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [22,24,25].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [23,24,25].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [20,21,26].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [20,22,26].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [20,23,26].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [21,24,26].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [22,24,26].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [23,24,26].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [20,21,27].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [20,22,27].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [20,23,27].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [21,24,27].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [22,24,27].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [23,24,27].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,28].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,22,28].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,23,28].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [21,24,28].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [22,24,28].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [23,24,28].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [20,21,29].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [20,22,29].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,23,29].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [21,24,29].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [22,24,29].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [23,24,29].contains i
def active (branch : Fin 36) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35] branch
def Satisfies (branch : Fin 36) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 27829673212097040
def mw1 : ℤ := 4675815663243456
def mw2 : ℤ := 16217373708232792
def mw3 : ℤ := 386153517232
def mw4 : ℤ := -22013891581028900
def mw5 : ℤ := 1775313837179750
def mw6 : ℤ := 3550627674359500
def mw7 : ℤ := 3905690441795450
def mw8 : ℤ := 4260753209231400
def mw9 : ℤ := 887656918589875
def mw10 : ℤ := 177531383717975
def mw11 : ℤ := 2201389158102890
def mw12 : ℤ := 1065186924661992
def mw13 : ℤ := 221913942637915
def mw14 : ℤ := 2751732888710146
def mw15 : ℤ := 4882106738034130
def mw16 : ℤ := 3550627651626070
def mw17 : ℤ := 7811380833577354
def mw18 : ℤ := 8521506363902568
def mw19 : ℤ := 1775313825813035
def mw20 : ℤ := 22013891440081634
def mw21 : ℤ := 39056904167886770
def mw22 : ℤ := 3550623059473210
def mw23 : ℤ := 7811370730841062
def mw24 : ℤ := 8521495342735704
def mw25 : ℤ := 1775311529736605
def mw26 : ℤ := 22013862968733902
def mw27 : ℤ := 39056853654205310
def wb0 : Weights := [(26,124)]
def wb0q : List (ℤ × Form) := [(124,TerminalTransportSmallRowTable.r26.form)]
theorem wb0_scan_active12 : scanOk active12 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active12 : valid rows active12 wb0 = true := (scan_valid_pairs rows active12 wb0 wb0q wb0_scan_active12).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows active12 wb0 wb0q wb0_scan_active12).2
theorem wb0_scan_active13 : scanOk active13 rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_active13 : valid rows active13 wb0 = true := (scan_valid_pairs rows active13 wb0 wb0q wb0_scan_active13).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,4280),(2,72816),(4,6848),(6,-26536),(7,13268),(8,2782),(10,1070),(11,2140)]
private def b0wq : List (ℤ × Form) := [(4280,TerminalTransportSmallRowTable.r1.form),(72816,TerminalTransportSmallRowTable.r2.form),(6848,TerminalTransportSmallRowTable.r4.form),(-26536,TerminalTransportSmallRowTable.r6.form),(13268,TerminalTransportSmallRowTable.r7.form),(2782,TerminalTransportSmallRowTable.r8.form),(1070,TerminalTransportSmallRowTable.r10.form),(2140,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,642),(13,-3852),(14,2354),(15,1070),(16,2568),(17,535),(18,107),(19,32),(20,1284),(21,535)]
private def b1wq : List (ℤ × Form) := [(642,TerminalTransportSmallRowTable.r12.form),(-3852,TerminalTransportSmallRowTable.r13.form),(2354,TerminalTransportSmallRowTable.r14.form),(1070,TerminalTransportSmallRowTable.r15.form),(2568,TerminalTransportSmallRowTable.r16.form),(535,TerminalTransportSmallRowTable.r17.form),(107,TerminalTransportSmallRowTable.r18.form),(32,TerminalTransportSmallRowTable.r19.form),(1284,TerminalTransportSmallRowTable.r20.form),(535,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    9026797304 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,21400),(2,364080),(4,34240),(6,-132680),(7,66340),(9,3959),(10,6634),(11,10700)]
private def b0wq : List (ℤ × Form) := [(21400,TerminalTransportSmallRowTable.r1.form),(364080,TerminalTransportSmallRowTable.r2.form),(34240,TerminalTransportSmallRowTable.r4.form),(-132680,TerminalTransportSmallRowTable.r6.form),(66340,TerminalTransportSmallRowTable.r7.form),(3959,TerminalTransportSmallRowTable.r9.form),(6634,TerminalTransportSmallRowTable.r10.form),(10700,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(12,2568),(13,-17976),(14,11770),(15,6634),(16,12840),(17,2675),(18,535),(19,160),(20,5136),(22,13268)]
private def b1wq : List (ℤ × Form) := [(2568,TerminalTransportSmallRowTable.r12.form),(-17976,TerminalTransportSmallRowTable.r13.form),(11770,TerminalTransportSmallRowTable.r14.form),(6634,TerminalTransportSmallRowTable.r15.form),(12840,TerminalTransportSmallRowTable.r16.form),(2675,TerminalTransportSmallRowTable.r17.form),(535,TerminalTransportSmallRowTable.r18.form),(160,TerminalTransportSmallRowTable.r19.form),(5136,TerminalTransportSmallRowTable.r20.form),(13268,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    45133985878 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,12840),(2,218448),(4,20544),(6,-79608),(7,39804),(9,1712),(10,9951),(11,6420)]
private def b0wq : List (ℤ × Form) := [(12840,TerminalTransportSmallRowTable.r1.form),(218448,TerminalTransportSmallRowTable.r2.form),(20544,TerminalTransportSmallRowTable.r4.form),(-79608,TerminalTransportSmallRowTable.r6.form),(39804,TerminalTransportSmallRowTable.r7.form),(1712,TerminalTransportSmallRowTable.r9.form),(9951,TerminalTransportSmallRowTable.r10.form),(6420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(12,214),(13,-8132),(14,7062),(15,6634),(16,7704),(17,1605),(18,321),(19,96),(20,428),(23,3317)]
private def b1wq : List (ℤ × Form) := [(214,TerminalTransportSmallRowTable.r12.form),(-8132,TerminalTransportSmallRowTable.r13.form),(7062,TerminalTransportSmallRowTable.r14.form),(6634,TerminalTransportSmallRowTable.r15.form),(7704,TerminalTransportSmallRowTable.r16.form),(1605,TerminalTransportSmallRowTable.r17.form),(321,TerminalTransportSmallRowTable.r18.form),(96,TerminalTransportSmallRowTable.r19.form),(428,TerminalTransportSmallRowTable.r20.form),(3317,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w))
    (b0wq ++ (b1wq))
    27080390200 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,4280),(2,72816),(4,6848),(6,-26536),(7,13268),(8,2782),(10,2354),(11,2140)]
private def b0wq : List (ℤ × Form) := [(4280,TerminalTransportSmallRowTable.r1.form),(72816,TerminalTransportSmallRowTable.r2.form),(6848,TerminalTransportSmallRowTable.r4.form),(-26536,TerminalTransportSmallRowTable.r6.form),(13268,TerminalTransportSmallRowTable.r7.form),(2782,TerminalTransportSmallRowTable.r8.form),(2354,TerminalTransportSmallRowTable.r10.form),(2140,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active3 : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active3 : valid rows active3 b0w = true := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active3 b0w b0wq b0w_scan_active3).2
private def b1w : Weights := [(13,-3852),(14,2354),(15,1070),(16,2568),(17,535),(18,107),(19,32),(21,535)]
private def b1wq : List (ℤ × Form) := [(-3852,TerminalTransportSmallRowTable.r13.form),(2354,TerminalTransportSmallRowTable.r14.form),(1070,TerminalTransportSmallRowTable.r15.form),(2568,TerminalTransportSmallRowTable.r16.form),(535,TerminalTransportSmallRowTable.r17.form),(107,TerminalTransportSmallRowTable.r18.form),(32,TerminalTransportSmallRowTable.r19.form),(535,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active3 : scanOk active3 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active3 : valid rows active3 b1w = true := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active3 b1w b1wq b1w_scan_active3).2
private def b2w : Weights := [(24,642)]
private def b2wq : List (ℤ × Form) := [(642,TerminalTransportSmallRowTable.r24.form)]
private theorem b2w_scan_active3 : scanOk active3 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active3 : valid rows active3 b2w = true := (scan_valid_pairs rows active3 b2w b2wq b2w_scan_active3).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active3 b2w b2wq b2w_scan_active3).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    9026797304 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active3, b1w_valid_active3, b2w_valid_active3⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,21400),(2,364080),(4,34240),(6,-132680),(7,66340),(9,3959),(10,11770),(11,10700)]
private def b0wq : List (ℤ × Form) := [(21400,TerminalTransportSmallRowTable.r1.form),(364080,TerminalTransportSmallRowTable.r2.form),(34240,TerminalTransportSmallRowTable.r4.form),(-132680,TerminalTransportSmallRowTable.r6.form),(66340,TerminalTransportSmallRowTable.r7.form),(3959,TerminalTransportSmallRowTable.r9.form),(11770,TerminalTransportSmallRowTable.r10.form),(10700,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active4 : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4 : valid rows active4 b0w = true := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4 b0w b0wq b0w_scan_active4).2
private def b1w : Weights := [(13,-17976),(14,11770),(15,6634),(16,12840),(17,2675),(18,535),(19,160),(22,13268)]
private def b1wq : List (ℤ × Form) := [(-17976,TerminalTransportSmallRowTable.r13.form),(11770,TerminalTransportSmallRowTable.r14.form),(6634,TerminalTransportSmallRowTable.r15.form),(12840,TerminalTransportSmallRowTable.r16.form),(2675,TerminalTransportSmallRowTable.r17.form),(535,TerminalTransportSmallRowTable.r18.form),(160,TerminalTransportSmallRowTable.r19.form),(13268,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active4 : scanOk active4 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active4 : valid rows active4 b1w = true := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active4 b1w b1wq b1w_scan_active4).2
private def b2w : Weights := [(24,2568)]
private def b2wq : List (ℤ × Form) := [(2568,TerminalTransportSmallRowTable.r24.form)]
private theorem b2w_scan_active4 : scanOk active4 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active4 : valid rows active4 b2w = true := (scan_valid_pairs rows active4 b2w b2wq b2w_scan_active4).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active4 b2w b2wq b2w_scan_active4).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    45133985878 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4, b1w_valid_active4, b2w_valid_active4⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,12840),(2,218448),(4,20544),(6,-79608),(7,39804),(9,1712),(10,10379),(11,6420)]
private def b0wq : List (ℤ × Form) := [(12840,TerminalTransportSmallRowTable.r1.form),(218448,TerminalTransportSmallRowTable.r2.form),(20544,TerminalTransportSmallRowTable.r4.form),(-79608,TerminalTransportSmallRowTable.r6.form),(39804,TerminalTransportSmallRowTable.r7.form),(1712,TerminalTransportSmallRowTable.r9.form),(10379,TerminalTransportSmallRowTable.r10.form),(6420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active5 : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5 : valid rows active5 b0w = true := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5 b0w b0wq b0w_scan_active5).2
private def b1w : Weights := [(13,-8132),(14,7062),(15,6634),(16,7704),(17,1605),(18,321),(19,96),(23,3317)]
private def b1wq : List (ℤ × Form) := [(-8132,TerminalTransportSmallRowTable.r13.form),(7062,TerminalTransportSmallRowTable.r14.form),(6634,TerminalTransportSmallRowTable.r15.form),(7704,TerminalTransportSmallRowTable.r16.form),(1605,TerminalTransportSmallRowTable.r17.form),(321,TerminalTransportSmallRowTable.r18.form),(96,TerminalTransportSmallRowTable.r19.form),(3317,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active5 : scanOk active5 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active5 : valid rows active5 b1w = true := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active5 b1w b1wq b1w_scan_active5).2
private def b2w : Weights := [(24,214)]
private def b2wq : List (ℤ × Form) := [(214,TerminalTransportSmallRowTable.r24.form)]
private theorem b2w_scan_active5 : scanOk active5 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active5 : valid rows active5 b2w = true := (scan_valid_pairs rows active5 b2w b2wq b2w_scan_active5).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active5 b2w b2wq b2w_scan_active5).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    27080390200 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5, b1w_valid_active5, b2w_valid_active5⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,2120),(2,36304),(4,3424),(5,16),(6,-13176),(7,6588),(8,1378),(10,530),(11,1060)]
private def b0wq : List (ℤ × Form) := [(2120,TerminalTransportSmallRowTable.r1.form),(36304,TerminalTransportSmallRowTable.r2.form),(3424,TerminalTransportSmallRowTable.r4.form),(16,TerminalTransportSmallRowTable.r5.form),(-13176,TerminalTransportSmallRowTable.r6.form),(6588,TerminalTransportSmallRowTable.r7.form),(1378,TerminalTransportSmallRowTable.r8.form),(530,TerminalTransportSmallRowTable.r10.form),(1060,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active6 : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6 : valid rows active6 b0w = true := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6 b0w b0wq b0w_scan_active6).2
private def b1w : Weights := [(12,318),(13,-1908),(14,1166),(15,530),(16,1272),(17,265),(18,53),(20,636),(21,265)]
private def b1wq : List (ℤ × Form) := [(318,TerminalTransportSmallRowTable.r12.form),(-1908,TerminalTransportSmallRowTable.r13.form),(1166,TerminalTransportSmallRowTable.r14.form),(530,TerminalTransportSmallRowTable.r15.form),(1272,TerminalTransportSmallRowTable.r16.form),(265,TerminalTransportSmallRowTable.r17.form),(53,TerminalTransportSmallRowTable.r18.form),(636,TerminalTransportSmallRowTable.r20.form),(265,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active6 : scanOk active6 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6 : valid rows active6 b1w = true := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6 b1w b1wq b1w_scan_active6).2
private def b2w : Weights := [(25,16)]
private def b2wq : List (ℤ × Form) := [(16,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active6 : scanOk active6 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active6 : valid rows active6 b2w = true := (scan_valid_pairs rows active6 b2w b2wq b2w_scan_active6).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active6 b2w b2wq b2w_scan_active6).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    4516574888 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6, b1w_valid_active6, b2w_valid_active6⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,10600),(2,181520),(4,17120),(5,80),(6,-65880),(7,32940),(9,1961),(10,3286),(11,5300)]
private def b0wq : List (ℤ × Form) := [(10600,TerminalTransportSmallRowTable.r1.form),(181520,TerminalTransportSmallRowTable.r2.form),(17120,TerminalTransportSmallRowTable.r4.form),(80,TerminalTransportSmallRowTable.r5.form),(-65880,TerminalTransportSmallRowTable.r6.form),(32940,TerminalTransportSmallRowTable.r7.form),(1961,TerminalTransportSmallRowTable.r9.form),(3286,TerminalTransportSmallRowTable.r10.form),(5300,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active7 : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active7 : valid rows active7 b0w = true := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active7 b0w b0wq b0w_scan_active7).2
private def b1w : Weights := [(12,1272),(13,-8904),(14,5830),(15,3286),(16,6360),(17,1325),(18,265),(20,2544),(22,6572)]
private def b1wq : List (ℤ × Form) := [(1272,TerminalTransportSmallRowTable.r12.form),(-8904,TerminalTransportSmallRowTable.r13.form),(5830,TerminalTransportSmallRowTable.r14.form),(3286,TerminalTransportSmallRowTable.r15.form),(6360,TerminalTransportSmallRowTable.r16.form),(1325,TerminalTransportSmallRowTable.r17.form),(265,TerminalTransportSmallRowTable.r18.form),(2544,TerminalTransportSmallRowTable.r20.form),(6572,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active7 : scanOk active7 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active7 : valid rows active7 b1w = true := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active7 b1w b1wq b1w_scan_active7).2
private def b2w : Weights := [(25,80)]
private def b2wq : List (ℤ × Form) := [(80,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active7 : scanOk active7 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active7 : valid rows active7 b2w = true := (scan_valid_pairs rows active7 b2w b2wq b2w_scan_active7).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active7 b2w b2wq b2w_scan_active7).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    22582874122 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active7, b1w_valid_active7, b2w_valid_active7⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(1,6360),(2,108912),(4,10272),(5,48),(6,-39528),(7,19764),(9,848),(10,4929),(11,3180)]
private def b0wq : List (ℤ × Form) := [(6360,TerminalTransportSmallRowTable.r1.form),(108912,TerminalTransportSmallRowTable.r2.form),(10272,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-39528,TerminalTransportSmallRowTable.r6.form),(19764,TerminalTransportSmallRowTable.r7.form),(848,TerminalTransportSmallRowTable.r9.form),(4929,TerminalTransportSmallRowTable.r10.form),(3180,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active8 : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active8 : valid rows active8 b0w = true := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active8 b0w b0wq b0w_scan_active8).2
private def b1w : Weights := [(12,106),(13,-4028),(14,3498),(15,3286),(16,3816),(17,795),(18,159),(20,212),(23,1643)]
private def b1wq : List (ℤ × Form) := [(106,TerminalTransportSmallRowTable.r12.form),(-4028,TerminalTransportSmallRowTable.r13.form),(3498,TerminalTransportSmallRowTable.r14.form),(3286,TerminalTransportSmallRowTable.r15.form),(3816,TerminalTransportSmallRowTable.r16.form),(795,TerminalTransportSmallRowTable.r17.form),(159,TerminalTransportSmallRowTable.r18.form),(212,TerminalTransportSmallRowTable.r20.form),(1643,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active8 : scanOk active8 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active8 : valid rows active8 b1w = true := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active8 b1w b1wq b1w_scan_active8).2
private def b2w : Weights := [(25,48)]
private def b2wq : List (ℤ × Form) := [(48,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active8 : scanOk active8 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active8 : valid rows active8 b2w = true := (scan_valid_pairs rows active8 b2w b2wq b2w_scan_active8).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active8 b2w b2wq b2w_scan_active8).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    13549723816 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active8, b1w_valid_active8, b2w_valid_active8⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(1,2120),(2,36304),(4,3424),(5,16),(6,-13176),(7,6588),(8,1378),(10,1166),(11,1060)]
private def b0wq : List (ℤ × Form) := [(2120,TerminalTransportSmallRowTable.r1.form),(36304,TerminalTransportSmallRowTable.r2.form),(3424,TerminalTransportSmallRowTable.r4.form),(16,TerminalTransportSmallRowTable.r5.form),(-13176,TerminalTransportSmallRowTable.r6.form),(6588,TerminalTransportSmallRowTable.r7.form),(1378,TerminalTransportSmallRowTable.r8.form),(1166,TerminalTransportSmallRowTable.r10.form),(1060,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active9 : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active9 : valid rows active9 b0w = true := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active9 b0w b0wq b0w_scan_active9).2
private def b1w : Weights := [(13,-1908),(14,1166),(15,530),(16,1272),(17,265),(18,53),(21,265)]
private def b1wq : List (ℤ × Form) := [(-1908,TerminalTransportSmallRowTable.r13.form),(1166,TerminalTransportSmallRowTable.r14.form),(530,TerminalTransportSmallRowTable.r15.form),(1272,TerminalTransportSmallRowTable.r16.form),(265,TerminalTransportSmallRowTable.r17.form),(53,TerminalTransportSmallRowTable.r18.form),(265,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active9 : scanOk active9 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active9 : valid rows active9 b1w = true := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active9 b1w b1wq b1w_scan_active9).2
private def b2w : Weights := [(24,318),(25,16)]
private def b2wq : List (ℤ × Form) := [(318,TerminalTransportSmallRowTable.r24.form),(16,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active9 : scanOk active9 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active9 : valid rows active9 b2w = true := (scan_valid_pairs rows active9 b2w b2wq b2w_scan_active9).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active9 b2w b2wq b2w_scan_active9).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    4516574888 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active9, b1w_valid_active9, b2w_valid_active9⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(1,10600),(2,181520),(4,17120),(5,80),(6,-65880),(7,32940),(9,1961),(10,5830),(11,5300)]
private def b0wq : List (ℤ × Form) := [(10600,TerminalTransportSmallRowTable.r1.form),(181520,TerminalTransportSmallRowTable.r2.form),(17120,TerminalTransportSmallRowTable.r4.form),(80,TerminalTransportSmallRowTable.r5.form),(-65880,TerminalTransportSmallRowTable.r6.form),(32940,TerminalTransportSmallRowTable.r7.form),(1961,TerminalTransportSmallRowTable.r9.form),(5830,TerminalTransportSmallRowTable.r10.form),(5300,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active10 : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active10 : valid rows active10 b0w = true := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active10 b0w b0wq b0w_scan_active10).2
private def b1w : Weights := [(13,-8904),(14,5830),(15,3286),(16,6360),(17,1325),(18,265),(22,6572)]
private def b1wq : List (ℤ × Form) := [(-8904,TerminalTransportSmallRowTable.r13.form),(5830,TerminalTransportSmallRowTable.r14.form),(3286,TerminalTransportSmallRowTable.r15.form),(6360,TerminalTransportSmallRowTable.r16.form),(1325,TerminalTransportSmallRowTable.r17.form),(265,TerminalTransportSmallRowTable.r18.form),(6572,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active10 : scanOk active10 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active10 : valid rows active10 b1w = true := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active10 b1w b1wq b1w_scan_active10).2
private def b2w : Weights := [(24,1272),(25,80)]
private def b2wq : List (ℤ × Form) := [(1272,TerminalTransportSmallRowTable.r24.form),(80,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active10 : scanOk active10 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active10 : valid rows active10 b2w = true := (scan_valid_pairs rows active10 b2w b2wq b2w_scan_active10).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active10 b2w b2wq b2w_scan_active10).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    22582874122 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active10, b1w_valid_active10, b2w_valid_active10⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(1,6360),(2,108912),(4,10272),(5,48),(6,-39528),(7,19764),(9,848),(10,5141),(11,3180)]
private def b0wq : List (ℤ × Form) := [(6360,TerminalTransportSmallRowTable.r1.form),(108912,TerminalTransportSmallRowTable.r2.form),(10272,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-39528,TerminalTransportSmallRowTable.r6.form),(19764,TerminalTransportSmallRowTable.r7.form),(848,TerminalTransportSmallRowTable.r9.form),(5141,TerminalTransportSmallRowTable.r10.form),(3180,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active11 : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active11 : valid rows active11 b0w = true := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active11 b0w b0wq b0w_scan_active11).2
private def b1w : Weights := [(13,-4028),(14,3498),(15,3286),(16,3816),(17,795),(18,159),(23,1643)]
private def b1wq : List (ℤ × Form) := [(-4028,TerminalTransportSmallRowTable.r13.form),(3498,TerminalTransportSmallRowTable.r14.form),(3286,TerminalTransportSmallRowTable.r15.form),(3816,TerminalTransportSmallRowTable.r16.form),(795,TerminalTransportSmallRowTable.r17.form),(159,TerminalTransportSmallRowTable.r18.form),(1643,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active11 : scanOk active11 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active11 : valid rows active11 b1w = true := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active11 b1w b1wq b1w_scan_active11).2
private def b2w : Weights := [(24,106),(25,48)]
private def b2wq : List (ℤ × Form) := [(106,TerminalTransportSmallRowTable.r24.form),(48,TerminalTransportSmallRowTable.r25.form)]
private theorem b2w_scan_active11 : scanOk active11 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active11 : valid rows active11 b2w = true := (scan_valid_pairs rows active11 b2w b2wq b2w_scan_active11).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active11 b2w b2wq b2w_scan_active11).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    13549723816 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active11, b1w_valid_active11, b2w_valid_active11⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(5,mw4),(8,4615815976667350),(10,mw5),(11,mw6)]
private def b0wq : List (ℤ × Form) := [(mw0,TerminalTransportSmallRowTable.r0.form),(mw1,TerminalTransportSmallRowTable.r1.form),(mw2,TerminalTransportSmallRowTable.r2.form),(mw3,TerminalTransportSmallRowTable.r3.form),(mw4,TerminalTransportSmallRowTable.r5.form),(4615815976667350,TerminalTransportSmallRowTable.r8.form),(mw5,TerminalTransportSmallRowTable.r10.form),(mw6,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active12 : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active12 : valid rows active12 b0w = true := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active12 b0w b0wq b0w_scan_active12).2
private def b1w : Weights := [(12,1065188302307850),(13,-6391129813847100),(14,mw7),(15,mw5),(16,mw8),(17,mw9),(18,mw10),(20,2130376604615700),(21,mw9)]
private def b1wq : List (ℤ × Form) := [(1065188302307850,TerminalTransportSmallRowTable.r12.form),(-6391129813847100,TerminalTransportSmallRowTable.r13.form),(mw7,TerminalTransportSmallRowTable.r14.form),(mw5,TerminalTransportSmallRowTable.r15.form),(mw8,TerminalTransportSmallRowTable.r16.form),(mw9,TerminalTransportSmallRowTable.r17.form),(mw10,TerminalTransportSmallRowTable.r18.form),(2130376604615700,TerminalTransportSmallRowTable.r20.form),(mw9,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active12 : scanOk active12 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active12 : valid rows active12 b1w = true := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active12 b1w b1wq b1w_scan_active12).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    21180532756674411744 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active12, b1w_valid_active12, wb0_valid_active12⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(5,mw4),(9,1313732239513015),(10,mw11),(11,mw6)]
private def b0wq : List (ℤ × Form) := [(mw0,TerminalTransportSmallRowTable.r0.form),(mw1,TerminalTransportSmallRowTable.r1.form),(mw2,TerminalTransportSmallRowTable.r2.form),(mw3,TerminalTransportSmallRowTable.r3.form),(mw4,TerminalTransportSmallRowTable.r5.form),(1313732239513015,TerminalTransportSmallRowTable.r9.form),(mw11,TerminalTransportSmallRowTable.r10.form),(mw6,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active13 : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active13 : valid rows active13 b0w = true := (scan_valid_pairs rows active13 b0w b0wq b0w_scan_active13).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active13 b0w b0wq b0w_scan_active13).2
private def b1w : Weights := [(12,852150641846280),(13,-5965054492923960),(14,mw7),(15,mw11),(16,mw8),(17,mw9),(18,mw10),(20,1704301283692560),(22,4402778316205780)]
private def b1wq : List (ℤ × Form) := [(852150641846280,TerminalTransportSmallRowTable.r12.form),(-5965054492923960,TerminalTransportSmallRowTable.r13.form),(mw7,TerminalTransportSmallRowTable.r14.form),(mw11,TerminalTransportSmallRowTable.r15.form),(mw8,TerminalTransportSmallRowTable.r16.form),(mw9,TerminalTransportSmallRowTable.r17.form),(mw10,TerminalTransportSmallRowTable.r18.form),(1704301283692560,TerminalTransportSmallRowTable.r20.form),(4402778316205780,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active13 : scanOk active13 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active13 : valid rows active13 b1w = true := (scan_valid_pairs rows active13 b1w b1wq b1w_scan_active13).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active13 b1w b1wq b1w_scan_active13).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (b0w ++ (b1w ++ (wb0)))
    (b0wq ++ (b1wq ++ (wb0q)))
    21180319719013950174 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active13, b1w_valid_active13, wb0_valid_active13⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, wb0q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,83489019636291120),(1,14027446989730368),(2,48652121124698376),(3,1158460551696),(5,-66041674743086700),(9,2840502139487600),(10,16510418685771675),(11,10651883023078500)]
private def b0wq : List (ℤ × Form) := [(83489019636291120,TerminalTransportSmallRowTable.r0.form),(14027446989730368,TerminalTransportSmallRowTable.r1.form),(48652121124698376,TerminalTransportSmallRowTable.r2.form),(1158460551696,TerminalTransportSmallRowTable.r3.form),(-66041674743086700,TerminalTransportSmallRowTable.r5.form),(2840502139487600,TerminalTransportSmallRowTable.r9.form),(16510418685771675,TerminalTransportSmallRowTable.r10.form),(10651883023078500,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active14 : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active14 : valid rows active14 b0w = true := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active14 b0w b0wq b0w_scan_active14).2
private def b1w : Weights := [(12,355062767435950),(13,-13492385162566100),(14,11717071325386350),(15,11006945790514450),(16,12782259627694200),(17,2662970755769625),(18,532594151153925),(20,710125534871900),(23,5503472895257225)]
private def b1wq : List (ℤ × Form) := [(355062767435950,TerminalTransportSmallRowTable.r12.form),(-13492385162566100,TerminalTransportSmallRowTable.r13.form),(11717071325386350,TerminalTransportSmallRowTable.r14.form),(11006945790514450,TerminalTransportSmallRowTable.r15.form),(12782259627694200,TerminalTransportSmallRowTable.r16.form),(2662970755769625,TerminalTransportSmallRowTable.r17.form),(532594151153925,TerminalTransportSmallRowTable.r18.form),(710125534871900,TerminalTransportSmallRowTable.r20.form),(5503472895257225,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active14 : scanOk active14 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active14 : valid rows active14 b1w = true := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active14 b1w b1wq b1w_scan_active14).2
private def b2w : Weights := [(26,372)]
private def b2wq : List (ℤ × Form) := [(372,TerminalTransportSmallRowTable.r26.form)]
private theorem b2w_scan_active14 : scanOk active14 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active14 : valid rows active14 b2w = true := (scan_valid_pairs rows active14 b2w b2wq b2w_scan_active14).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active14 b2w b2wq b2w_scan_active14).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    63538757767883747632 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active14, b1w_valid_active14, b2w_valid_active14⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(5,mw4),(8,4615815976667350),(10,mw7),(11,mw6)]
private def b0wq : List (ℤ × Form) := [(mw0,TerminalTransportSmallRowTable.r0.form),(mw1,TerminalTransportSmallRowTable.r1.form),(mw2,TerminalTransportSmallRowTable.r2.form),(mw3,TerminalTransportSmallRowTable.r3.form),(mw4,TerminalTransportSmallRowTable.r5.form),(4615815976667350,TerminalTransportSmallRowTable.r8.form),(mw7,TerminalTransportSmallRowTable.r10.form),(mw6,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active15 : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active15 : valid rows active15 b0w = true := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active15 b0w b0wq b0w_scan_active15).2
private def b1w : Weights := [(13,-6391129813847100),(14,mw7),(15,mw5),(16,mw8),(17,mw9),(18,mw10),(21,mw9)]
private def b1wq : List (ℤ × Form) := [(-6391129813847100,TerminalTransportSmallRowTable.r13.form),(mw7,TerminalTransportSmallRowTable.r14.form),(mw5,TerminalTransportSmallRowTable.r15.form),(mw8,TerminalTransportSmallRowTable.r16.form),(mw9,TerminalTransportSmallRowTable.r17.form),(mw10,TerminalTransportSmallRowTable.r18.form),(mw9,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active15 : scanOk active15 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active15 : valid rows active15 b1w = true := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active15 b1w b1wq b1w_scan_active15).2
private def b2w : Weights := [(24,1065188302307850),(26,124)]
private def b2wq : List (ℤ × Form) := [(1065188302307850,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r26.form)]
private theorem b2w_scan_active15 : scanOk active15 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active15 : valid rows active15 b2w = true := (scan_valid_pairs rows active15 b2w b2wq b2w_scan_active15).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active15 b2w b2wq b2w_scan_active15).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    21180532756674411744 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active15, b1w_valid_active15, b2w_valid_active15⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(5,mw4),(9,1313732239513015),(10,mw7),(11,mw6)]
private def b0wq : List (ℤ × Form) := [(mw0,TerminalTransportSmallRowTable.r0.form),(mw1,TerminalTransportSmallRowTable.r1.form),(mw2,TerminalTransportSmallRowTable.r2.form),(mw3,TerminalTransportSmallRowTable.r3.form),(mw4,TerminalTransportSmallRowTable.r5.form),(1313732239513015,TerminalTransportSmallRowTable.r9.form),(mw7,TerminalTransportSmallRowTable.r10.form),(mw6,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active16 : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active16 : valid rows active16 b0w = true := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active16 b0w b0wq b0w_scan_active16).2
private def b1w : Weights := [(13,-5965054492923960),(14,mw7),(15,mw11),(16,mw8),(17,mw9),(18,mw10),(22,4402778316205780)]
private def b1wq : List (ℤ × Form) := [(-5965054492923960,TerminalTransportSmallRowTable.r13.form),(mw7,TerminalTransportSmallRowTable.r14.form),(mw11,TerminalTransportSmallRowTable.r15.form),(mw8,TerminalTransportSmallRowTable.r16.form),(mw9,TerminalTransportSmallRowTable.r17.form),(mw10,TerminalTransportSmallRowTable.r18.form),(4402778316205780,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active16 : scanOk active16 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active16 : valid rows active16 b1w = true := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active16 b1w b1wq b1w_scan_active16).2
private def b2w : Weights := [(24,852150641846280),(26,124)]
private def b2wq : List (ℤ × Form) := [(852150641846280,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r26.form)]
private theorem b2w_scan_active16 : scanOk active16 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active16 : valid rows active16 b2w = true := (scan_valid_pairs rows active16 b2w b2wq b2w_scan_active16).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active16 b2w b2wq b2w_scan_active16).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    21180319719013950174 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active16, b1w_valid_active16, b2w_valid_active16⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,83489019636291120),(1,14027446989730368),(2,48652121124698376),(3,1158460551696),(5,-66041674743086700),(9,2840502139487600),(10,17220544220643575),(11,10651883023078500)]
private def b0wq : List (ℤ × Form) := [(83489019636291120,TerminalTransportSmallRowTable.r0.form),(14027446989730368,TerminalTransportSmallRowTable.r1.form),(48652121124698376,TerminalTransportSmallRowTable.r2.form),(1158460551696,TerminalTransportSmallRowTable.r3.form),(-66041674743086700,TerminalTransportSmallRowTable.r5.form),(2840502139487600,TerminalTransportSmallRowTable.r9.form),(17220544220643575,TerminalTransportSmallRowTable.r10.form),(10651883023078500,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active17 : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active17 : valid rows active17 b0w = true := (scan_valid_pairs rows active17 b0w b0wq b0w_scan_active17).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active17 b0w b0wq b0w_scan_active17).2
private def b1w : Weights := [(13,-13492385162566100),(14,11717071325386350),(15,11006945790514450),(16,12782259627694200),(17,2662970755769625),(18,532594151153925),(23,5503472895257225)]
private def b1wq : List (ℤ × Form) := [(-13492385162566100,TerminalTransportSmallRowTable.r13.form),(11717071325386350,TerminalTransportSmallRowTable.r14.form),(11006945790514450,TerminalTransportSmallRowTable.r15.form),(12782259627694200,TerminalTransportSmallRowTable.r16.form),(2662970755769625,TerminalTransportSmallRowTable.r17.form),(532594151153925,TerminalTransportSmallRowTable.r18.form),(5503472895257225,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active17 : scanOk active17 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active17 : valid rows active17 b1w = true := (scan_valid_pairs rows active17 b1w b1wq b1w_scan_active17).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active17 b1w b1wq b1w_scan_active17).2
private def b2w : Weights := [(24,355062767435950),(26,372)]
private def b2wq : List (ℤ × Form) := [(355062767435950,TerminalTransportSmallRowTable.r24.form),(372,TerminalTransportSmallRowTable.r26.form)]
private theorem b2w_scan_active17 : scanOk active17 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active17 : valid rows active17 b2w = true := (scan_valid_pairs rows active17 b2w b2wq b2w_scan_active17).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active17 b2w b2wq b2w_scan_active17).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    63538757767883747632 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active17, b1w_valid_active17, b2w_valid_active17⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,6957512970079436),(1,1169056069179556),(2,4056203704009272),(3,200203359652),(5,-5503465777420292),(8,1153952501717158),(10,443827885275830),(11,887655770551660)]
private def b0wq : List (ℤ × Form) := [(6957512970079436,TerminalTransportSmallRowTable.r0.form),(1169056069179556,TerminalTransportSmallRowTable.r1.form),(4056203704009272,TerminalTransportSmallRowTable.r2.form),(200203359652,TerminalTransportSmallRowTable.r3.form),(-5503465777420292,TerminalTransportSmallRowTable.r5.form),(1153952501717158,TerminalTransportSmallRowTable.r8.form),(443827885275830,TerminalTransportSmallRowTable.r10.form),(887655770551660,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active18 : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active18 : valid rows active18 b0w = true := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).2
private def b1w : Weights := [(12,266296731165498),(13,-1597780386992988),(14,976421347606826),(15,443827885275830),(16,mw12),(17,mw13),(18,44382788527583),(20,532593462330996),(21,mw13)]
private def b1wq : List (ℤ × Form) := [(266296731165498,TerminalTransportSmallRowTable.r12.form),(-1597780386992988,TerminalTransportSmallRowTable.r13.form),(976421347606826,TerminalTransportSmallRowTable.r14.form),(443827885275830,TerminalTransportSmallRowTable.r15.form),(mw12,TerminalTransportSmallRowTable.r16.form),(mw13,TerminalTransportSmallRowTable.r17.form),(44382788527583,TerminalTransportSmallRowTable.r18.form),(532593462330996,TerminalTransportSmallRowTable.r20.form),(mw13,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active18 : scanOk active18 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active18 : valid rows active18 b1w = true := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).2
private def b2w : Weights := [(27,124)]
private def b2wq : List (ℤ × Form) := [(124,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active18 : scanOk active18 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active18 : valid rows active18 b2w = true := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5574078790290670088 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active18, b1w_valid_active18, b2w_valid_active18⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,34787564850397180),(1,5845280345897780),(2,20281018520046360),(3,1001016798260),(5,-27517328887101460),(9,1642163175520571),(10,mw14),(11,4438278852758300)]
private def b0wq : List (ℤ × Form) := [(34787564850397180,TerminalTransportSmallRowTable.r0.form),(5845280345897780,TerminalTransportSmallRowTable.r1.form),(20281018520046360,TerminalTransportSmallRowTable.r2.form),(1001016798260,TerminalTransportSmallRowTable.r3.form),(-27517328887101460,TerminalTransportSmallRowTable.r5.form),(1642163175520571,TerminalTransportSmallRowTable.r9.form),(mw14,TerminalTransportSmallRowTable.r10.form),(4438278852758300,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active19 : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active19 : valid rows active19 b0w = true := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).2
private def b1w : Weights := [(12,mw12),(13,-7456308472633944),(14,mw15),(15,mw14),(16,5325934623309960),(17,1109569713189575),(18,mw13),(20,2130373849323984),(22,5503465777420292)]
private def b1wq : List (ℤ × Form) := [(mw12,TerminalTransportSmallRowTable.r12.form),(-7456308472633944,TerminalTransportSmallRowTable.r13.form),(mw15,TerminalTransportSmallRowTable.r14.form),(mw14,TerminalTransportSmallRowTable.r15.form),(5325934623309960,TerminalTransportSmallRowTable.r16.form),(1109569713189575,TerminalTransportSmallRowTable.r17.form),(mw13,TerminalTransportSmallRowTable.r18.form),(2130373849323984,TerminalTransportSmallRowTable.r20.form),(5503465777420292,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active19 : scanOk active19 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active19 : valid rows active19 b1w = true := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).2
private def b2w : Weights := [(27,620)]
private def b2wq : List (ℤ × Form) := [(620,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active19 : scanOk active19 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active19 : valid rows active19 b2w = true := (scan_valid_pairs rows active19 b2w b2wq b2w_scan_active19).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active19 b2w b2wq b2w_scan_active19).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    27870127654722184942 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active19, b1w_valid_active19, b2w_valid_active19⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,20872538910238308),(1,3507168207538668),(2,12168611112027816),(3,600610078956),(5,-16510397332260876),(9,710124616441328),(10,4127599333065219),(11,2662967311654980)]
private def b0wq : List (ℤ × Form) := [(20872538910238308,TerminalTransportSmallRowTable.r0.form),(3507168207538668,TerminalTransportSmallRowTable.r1.form),(12168611112027816,TerminalTransportSmallRowTable.r2.form),(600610078956,TerminalTransportSmallRowTable.r3.form),(-16510397332260876,TerminalTransportSmallRowTable.r5.form),(710124616441328,TerminalTransportSmallRowTable.r9.form),(4127599333065219,TerminalTransportSmallRowTable.r10.form),(2662967311654980,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active20 : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active20 : valid rows active20 b0w = true := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active20 b0w b0wq b0w_scan_active20).2
private def b1w : Weights := [(12,88765577055166),(13,-3373091928096308),(14,2929264042820478),(15,mw14),(16,3195560773985976),(17,665741827913745),(18,133148365582749),(20,177531154110332),(23,1375866444355073)]
private def b1wq : List (ℤ × Form) := [(88765577055166,TerminalTransportSmallRowTable.r12.form),(-3373091928096308,TerminalTransportSmallRowTable.r13.form),(2929264042820478,TerminalTransportSmallRowTable.r14.form),(mw14,TerminalTransportSmallRowTable.r15.form),(3195560773985976,TerminalTransportSmallRowTable.r16.form),(665741827913745,TerminalTransportSmallRowTable.r17.form),(133148365582749,TerminalTransportSmallRowTable.r18.form),(177531154110332,TerminalTransportSmallRowTable.r20.form),(1375866444355073,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active20 : scanOk active20 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active20 : valid rows active20 b1w = true := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active20 b1w b1wq b1w_scan_active20).2
private def b2w : Weights := [(27,372)]
private def b2wq : List (ℤ × Form) := [(372,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active20 : scanOk active20 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active20 : valid rows active20 b2w = true := (scan_valid_pairs rows active20 b2w b2wq b2w_scan_active20).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active20 b2w b2wq b2w_scan_active20).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    16721526246255568936 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active20, b1w_valid_active20, b2w_valid_active20⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,6957512970079436),(1,1169056069179556),(2,4056203704009272),(3,200203359652),(5,-5503465777420292),(8,1153952501717158),(10,976421347606826),(11,887655770551660)]
private def b0wq : List (ℤ × Form) := [(6957512970079436,TerminalTransportSmallRowTable.r0.form),(1169056069179556,TerminalTransportSmallRowTable.r1.form),(4056203704009272,TerminalTransportSmallRowTable.r2.form),(200203359652,TerminalTransportSmallRowTable.r3.form),(-5503465777420292,TerminalTransportSmallRowTable.r5.form),(1153952501717158,TerminalTransportSmallRowTable.r8.form),(976421347606826,TerminalTransportSmallRowTable.r10.form),(887655770551660,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active21 : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active21 : valid rows active21 b0w = true := (scan_valid_pairs rows active21 b0w b0wq b0w_scan_active21).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active21 b0w b0wq b0w_scan_active21).2
private def b1w : Weights := [(13,-1597780386992988),(14,976421347606826),(15,443827885275830),(16,mw12),(17,mw13),(18,44382788527583),(21,mw13)]
private def b1wq : List (ℤ × Form) := [(-1597780386992988,TerminalTransportSmallRowTable.r13.form),(976421347606826,TerminalTransportSmallRowTable.r14.form),(443827885275830,TerminalTransportSmallRowTable.r15.form),(mw12,TerminalTransportSmallRowTable.r16.form),(mw13,TerminalTransportSmallRowTable.r17.form),(44382788527583,TerminalTransportSmallRowTable.r18.form),(mw13,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active21 : scanOk active21 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active21 : valid rows active21 b1w = true := (scan_valid_pairs rows active21 b1w b1wq b1w_scan_active21).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active21 b1w b1wq b1w_scan_active21).2
private def b2w : Weights := [(24,266296731165498),(27,124)]
private def b2wq : List (ℤ × Form) := [(266296731165498,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active21 : scanOk active21 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active21 : valid rows active21 b2w = true := (scan_valid_pairs rows active21 b2w b2wq b2w_scan_active21).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active21 b2w b2wq b2w_scan_active21).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5574078790290670088 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active21, b1w_valid_active21, b2w_valid_active21⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,34787564850397180),(1,5845280345897780),(2,20281018520046360),(3,1001016798260),(5,-27517328887101460),(9,1642163175520571),(10,mw15),(11,4438278852758300)]
private def b0wq : List (ℤ × Form) := [(34787564850397180,TerminalTransportSmallRowTable.r0.form),(5845280345897780,TerminalTransportSmallRowTable.r1.form),(20281018520046360,TerminalTransportSmallRowTable.r2.form),(1001016798260,TerminalTransportSmallRowTable.r3.form),(-27517328887101460,TerminalTransportSmallRowTable.r5.form),(1642163175520571,TerminalTransportSmallRowTable.r9.form),(mw15,TerminalTransportSmallRowTable.r10.form),(4438278852758300,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active22 : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active22 : valid rows active22 b0w = true := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active22 b0w b0wq b0w_scan_active22).2
private def b1w : Weights := [(13,-7456308472633944),(14,mw15),(15,mw14),(16,5325934623309960),(17,1109569713189575),(18,mw13),(22,5503465777420292)]
private def b1wq : List (ℤ × Form) := [(-7456308472633944,TerminalTransportSmallRowTable.r13.form),(mw15,TerminalTransportSmallRowTable.r14.form),(mw14,TerminalTransportSmallRowTable.r15.form),(5325934623309960,TerminalTransportSmallRowTable.r16.form),(1109569713189575,TerminalTransportSmallRowTable.r17.form),(mw13,TerminalTransportSmallRowTable.r18.form),(5503465777420292,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active22 : scanOk active22 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active22 : valid rows active22 b1w = true := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active22 b1w b1wq b1w_scan_active22).2
private def b2w : Weights := [(24,mw12),(27,620)]
private def b2wq : List (ℤ × Form) := [(mw12,TerminalTransportSmallRowTable.r24.form),(620,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active22 : scanOk active22 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active22 : valid rows active22 b2w = true := (scan_valid_pairs rows active22 b2w b2wq b2w_scan_active22).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active22 b2w b2wq b2w_scan_active22).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    27870127654722184942 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active22, b1w_valid_active22, b2w_valid_active22⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,20872538910238308),(1,3507168207538668),(2,12168611112027816),(3,600610078956),(5,-16510397332260876),(9,710124616441328),(10,4305130487175551),(11,2662967311654980)]
private def b0wq : List (ℤ × Form) := [(20872538910238308,TerminalTransportSmallRowTable.r0.form),(3507168207538668,TerminalTransportSmallRowTable.r1.form),(12168611112027816,TerminalTransportSmallRowTable.r2.form),(600610078956,TerminalTransportSmallRowTable.r3.form),(-16510397332260876,TerminalTransportSmallRowTable.r5.form),(710124616441328,TerminalTransportSmallRowTable.r9.form),(4305130487175551,TerminalTransportSmallRowTable.r10.form),(2662967311654980,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active23 : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active23 : valid rows active23 b0w = true := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active23 b0w b0wq b0w_scan_active23).2
private def b1w : Weights := [(13,-3373091928096308),(14,2929264042820478),(15,mw14),(16,3195560773985976),(17,665741827913745),(18,133148365582749),(23,1375866444355073)]
private def b1wq : List (ℤ × Form) := [(-3373091928096308,TerminalTransportSmallRowTable.r13.form),(2929264042820478,TerminalTransportSmallRowTable.r14.form),(mw14,TerminalTransportSmallRowTable.r15.form),(3195560773985976,TerminalTransportSmallRowTable.r16.form),(665741827913745,TerminalTransportSmallRowTable.r17.form),(133148365582749,TerminalTransportSmallRowTable.r18.form),(1375866444355073,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active23 : scanOk active23 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active23 : valid rows active23 b1w = true := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active23 b1w b1wq b1w_scan_active23).2
private def b2w : Weights := [(24,88765577055166),(27,372)]
private def b2wq : List (ℤ × Form) := [(88765577055166,TerminalTransportSmallRowTable.r24.form),(372,TerminalTransportSmallRowTable.r27.form)]
private theorem b2w_scan_active23 : scanOk active23 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active23 : valid rows active23 b2w = true := (scan_valid_pairs rows active23 b2w b2wq b2w_scan_active23).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active23 b2w b2wq b2w_scan_active23).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    16721526246255568936 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active23, b1w_valid_active23, b2w_valid_active23⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,55659346067840608),(1,9351631266621104),(2,32434747208793912),(3,772307034464),(5,-44027782880163268),(8,9231631894227782),(10,mw16),(11,7101255303252140)]
private def b0wq : List (ℤ × Form) := [(55659346067840608,TerminalTransportSmallRowTable.r0.form),(9351631266621104,TerminalTransportSmallRowTable.r1.form),(32434747208793912,TerminalTransportSmallRowTable.r2.form),(772307034464,TerminalTransportSmallRowTable.r3.form),(-44027782880163268,TerminalTransportSmallRowTable.r5.form),(9231631894227782,TerminalTransportSmallRowTable.r8.form),(mw16,TerminalTransportSmallRowTable.r10.form),(7101255303252140,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active24 : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active24 : valid rows active24 b0w = true := (scan_valid_pairs rows active24 b0w b0wq b0w_scan_active24).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active24 b0w b0wq b0w_scan_active24).2
private def b1w : Weights := [(12,2130376590975642),(13,-12782259545853852),(14,mw17),(15,mw16),(16,mw18),(17,mw19),(18,355062765162607),(20,4260753181951284),(21,mw19)]
private def b1wq : List (ℤ × Form) := [(2130376590975642,TerminalTransportSmallRowTable.r12.form),(-12782259545853852,TerminalTransportSmallRowTable.r13.form),(mw17,TerminalTransportSmallRowTable.r14.form),(mw16,TerminalTransportSmallRowTable.r15.form),(mw18,TerminalTransportSmallRowTable.r16.form),(mw19,TerminalTransportSmallRowTable.r17.form),(355062765162607,TerminalTransportSmallRowTable.r18.form),(4260753181951284,TerminalTransportSmallRowTable.r20.form),(mw19,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active24 : scanOk active24 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active24 : valid rows active24 b1w = true := (scan_valid_pairs rows active24 b1w b1wq b1w_scan_active24).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active24 b1w b1wq b1w_scan_active24).2
private def b2w : Weights := [(28,124)]
private def b2wq : List (ℤ × Form) := [(124,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active24 : scanOk active24 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active24 : valid rows active24 b2w = true := (scan_valid_pairs rows active24 b2w b2wq b2w_scan_active24).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active24 b2w b2wq b2w_scan_active24).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    42361065202757850976 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active24, b1w_valid_active24, b2w_valid_active24⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,278296730339203040),(1,46758156333105520),(2,162173736043969560),(3,3861535172320),(5,-220138914400816340),(9,13137322311016459),(10,mw20),(11,35506276516260700)]
private def b0wq : List (ℤ × Form) := [(278296730339203040,TerminalTransportSmallRowTable.r0.form),(46758156333105520,TerminalTransportSmallRowTable.r1.form),(162173736043969560,TerminalTransportSmallRowTable.r2.form),(3861535172320,TerminalTransportSmallRowTable.r3.form),(-220138914400816340,TerminalTransportSmallRowTable.r5.form),(13137322311016459,TerminalTransportSmallRowTable.r9.form),(mw20,TerminalTransportSmallRowTable.r10.form),(35506276516260700,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active25 : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active25 : valid rows active25 b0w = true := (scan_valid_pairs rows active25 b0w b0wq b0w_scan_active25).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active25 b0w b0wq b0w_scan_active25).2
private def b1w : Weights := [(12,mw18),(13,-59650544547317976),(14,mw21),(15,mw20),(16,42607531819512840),(17,8876569129065175),(18,mw19),(20,17043012727805136),(22,44027782880163268)]
private def b1wq : List (ℤ × Form) := [(mw18,TerminalTransportSmallRowTable.r12.form),(-59650544547317976,TerminalTransportSmallRowTable.r13.form),(mw21,TerminalTransportSmallRowTable.r14.form),(mw20,TerminalTransportSmallRowTable.r15.form),(42607531819512840,TerminalTransportSmallRowTable.r16.form),(8876569129065175,TerminalTransportSmallRowTable.r17.form),(mw19,TerminalTransportSmallRowTable.r18.form),(17043012727805136,TerminalTransportSmallRowTable.r20.form),(44027782880163268,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active25 : scanOk active25 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active25 : valid rows active25 b1w = true := (scan_valid_pairs rows active25 b1w b1wq b1w_scan_active25).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active25 b1w b1wq b1w_scan_active25).2
private def b2w : Weights := [(28,620)]
private def b2wq : List (ℤ × Form) := [(620,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active25 : scanOk active25 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active25 : valid rows active25 b2w = true := (scan_valid_pairs rows active25 b2w b2wq b2w_scan_active25).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active25 b2w b2wq b2w_scan_active25).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    211803195637198279238 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active25, b1w_valid_active25, b2w_valid_active25⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,166978038203521824),(1,28054893799863312),(2,97304241626381736),(3,2316921103392),(5,-132083348640489804),(9,5681004242601712),(10,33020837160122451),(11,21303765909756420)]
private def b0wq : List (ℤ × Form) := [(166978038203521824,TerminalTransportSmallRowTable.r0.form),(28054893799863312,TerminalTransportSmallRowTable.r1.form),(97304241626381736,TerminalTransportSmallRowTable.r2.form),(2316921103392,TerminalTransportSmallRowTable.r3.form),(-132083348640489804,TerminalTransportSmallRowTable.r5.form),(5681004242601712,TerminalTransportSmallRowTable.r9.form),(33020837160122451,TerminalTransportSmallRowTable.r10.form),(21303765909756420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active26 : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active26 : valid rows active26 b0w = true := (scan_valid_pairs rows active26 b0w b0wq b0w_scan_active26).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active26 b0w b0wq b0w_scan_active26).2
private def b1w : Weights := [(12,710125530325214),(13,-26984770152358132),(14,23434142500732062),(15,mw20),(16,25564519091707704),(17,5325941477439105),(18,1065188295487821),(20,1420251060650428),(23,11006945720040817)]
private def b1wq : List (ℤ × Form) := [(710125530325214,TerminalTransportSmallRowTable.r12.form),(-26984770152358132,TerminalTransportSmallRowTable.r13.form),(23434142500732062,TerminalTransportSmallRowTable.r14.form),(mw20,TerminalTransportSmallRowTable.r15.form),(25564519091707704,TerminalTransportSmallRowTable.r16.form),(5325941477439105,TerminalTransportSmallRowTable.r17.form),(1065188295487821,TerminalTransportSmallRowTable.r18.form),(1420251060650428,TerminalTransportSmallRowTable.r20.form),(11006945720040817,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active26 : scanOk active26 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active26 : valid rows active26 b1w = true := (scan_valid_pairs rows active26 b1w b1wq b1w_scan_active26).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active26 b1w b1wq b1w_scan_active26).2
private def b2w : Weights := [(28,372)]
private def b2wq : List (ℤ × Form) := [(372,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active26 : scanOk active26 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active26 : valid rows active26 b2w = true := (scan_valid_pairs rows active26 b2w b2wq b2w_scan_active26).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active26 b2w b2wq b2w_scan_active26).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    127077514604030951216 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active26, b1w_valid_active26, b2w_valid_active26⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,55659346067840608),(1,9351631266621104),(2,32434747208793912),(3,772307034464),(5,-44027782880163268),(8,9231631894227782),(10,mw17),(11,7101255303252140)]
private def b0wq : List (ℤ × Form) := [(55659346067840608,TerminalTransportSmallRowTable.r0.form),(9351631266621104,TerminalTransportSmallRowTable.r1.form),(32434747208793912,TerminalTransportSmallRowTable.r2.form),(772307034464,TerminalTransportSmallRowTable.r3.form),(-44027782880163268,TerminalTransportSmallRowTable.r5.form),(9231631894227782,TerminalTransportSmallRowTable.r8.form),(mw17,TerminalTransportSmallRowTable.r10.form),(7101255303252140,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active27 : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active27 : valid rows active27 b0w = true := (scan_valid_pairs rows active27 b0w b0wq b0w_scan_active27).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active27 b0w b0wq b0w_scan_active27).2
private def b1w : Weights := [(13,-12782259545853852),(14,mw17),(15,mw16),(16,mw18),(17,mw19),(18,355062765162607),(21,mw19)]
private def b1wq : List (ℤ × Form) := [(-12782259545853852,TerminalTransportSmallRowTable.r13.form),(mw17,TerminalTransportSmallRowTable.r14.form),(mw16,TerminalTransportSmallRowTable.r15.form),(mw18,TerminalTransportSmallRowTable.r16.form),(mw19,TerminalTransportSmallRowTable.r17.form),(355062765162607,TerminalTransportSmallRowTable.r18.form),(mw19,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active27 : scanOk active27 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active27 : valid rows active27 b1w = true := (scan_valid_pairs rows active27 b1w b1wq b1w_scan_active27).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active27 b1w b1wq b1w_scan_active27).2
private def b2w : Weights := [(24,2130376590975642),(28,124)]
private def b2wq : List (ℤ × Form) := [(2130376590975642,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active27 : scanOk active27 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active27 : valid rows active27 b2w = true := (scan_valid_pairs rows active27 b2w b2wq b2w_scan_active27).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active27 b2w b2wq b2w_scan_active27).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    42361065202757850976 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active27, b1w_valid_active27, b2w_valid_active27⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,278296730339203040),(1,46758156333105520),(2,162173736043969560),(3,3861535172320),(5,-220138914400816340),(9,13137322311016459),(10,mw21),(11,35506276516260700)]
private def b0wq : List (ℤ × Form) := [(278296730339203040,TerminalTransportSmallRowTable.r0.form),(46758156333105520,TerminalTransportSmallRowTable.r1.form),(162173736043969560,TerminalTransportSmallRowTable.r2.form),(3861535172320,TerminalTransportSmallRowTable.r3.form),(-220138914400816340,TerminalTransportSmallRowTable.r5.form),(13137322311016459,TerminalTransportSmallRowTable.r9.form),(mw21,TerminalTransportSmallRowTable.r10.form),(35506276516260700,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active28 : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active28 : valid rows active28 b0w = true := (scan_valid_pairs rows active28 b0w b0wq b0w_scan_active28).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active28 b0w b0wq b0w_scan_active28).2
private def b1w : Weights := [(13,-59650544547317976),(14,mw21),(15,mw20),(16,42607531819512840),(17,8876569129065175),(18,mw19),(22,44027782880163268)]
private def b1wq : List (ℤ × Form) := [(-59650544547317976,TerminalTransportSmallRowTable.r13.form),(mw21,TerminalTransportSmallRowTable.r14.form),(mw20,TerminalTransportSmallRowTable.r15.form),(42607531819512840,TerminalTransportSmallRowTable.r16.form),(8876569129065175,TerminalTransportSmallRowTable.r17.form),(mw19,TerminalTransportSmallRowTable.r18.form),(44027782880163268,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active28 : scanOk active28 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active28 : valid rows active28 b1w = true := (scan_valid_pairs rows active28 b1w b1wq b1w_scan_active28).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active28 b1w b1wq b1w_scan_active28).2
private def b2w : Weights := [(24,mw18),(28,620)]
private def b2wq : List (ℤ × Form) := [(mw18,TerminalTransportSmallRowTable.r24.form),(620,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active28 : scanOk active28 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active28 : valid rows active28 b2w = true := (scan_valid_pairs rows active28 b2w b2wq b2w_scan_active28).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active28 b2w b2wq b2w_scan_active28).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    211803195637198279238 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active28, b1w_valid_active28, b2w_valid_active28⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,166978038203521824),(1,28054893799863312),(2,97304241626381736),(3,2316921103392),(5,-132083348640489804),(9,5681004242601712),(10,34441088220772879),(11,21303765909756420)]
private def b0wq : List (ℤ × Form) := [(166978038203521824,TerminalTransportSmallRowTable.r0.form),(28054893799863312,TerminalTransportSmallRowTable.r1.form),(97304241626381736,TerminalTransportSmallRowTable.r2.form),(2316921103392,TerminalTransportSmallRowTable.r3.form),(-132083348640489804,TerminalTransportSmallRowTable.r5.form),(5681004242601712,TerminalTransportSmallRowTable.r9.form),(34441088220772879,TerminalTransportSmallRowTable.r10.form),(21303765909756420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active29 : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active29 : valid rows active29 b0w = true := (scan_valid_pairs rows active29 b0w b0wq b0w_scan_active29).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active29 b0w b0wq b0w_scan_active29).2
private def b1w : Weights := [(13,-26984770152358132),(14,23434142500732062),(15,mw20),(16,25564519091707704),(17,5325941477439105),(18,1065188295487821),(23,11006945720040817)]
private def b1wq : List (ℤ × Form) := [(-26984770152358132,TerminalTransportSmallRowTable.r13.form),(23434142500732062,TerminalTransportSmallRowTable.r14.form),(mw20,TerminalTransportSmallRowTable.r15.form),(25564519091707704,TerminalTransportSmallRowTable.r16.form),(5325941477439105,TerminalTransportSmallRowTable.r17.form),(1065188295487821,TerminalTransportSmallRowTable.r18.form),(11006945720040817,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active29 : scanOk active29 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active29 : valid rows active29 b1w = true := (scan_valid_pairs rows active29 b1w b1wq b1w_scan_active29).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active29 b1w b1wq b1w_scan_active29).2
private def b2w : Weights := [(24,710125530325214),(28,372)]
private def b2wq : List (ℤ × Form) := [(710125530325214,TerminalTransportSmallRowTable.r24.form),(372,TerminalTransportSmallRowTable.r28.form)]
private theorem b2w_scan_active29 : scanOk active29 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active29 : valid rows active29 b2w = true := (scan_valid_pairs rows active29 b2w b2wq b2w_scan_active29).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active29 b2w b2wq b2w_scan_active29).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    127077514604030951216 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active29, b1w_valid_active29, b2w_valid_active29⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,55660103404282016),(1,9352448493570640),(2,32449629424402504),(3,1601626877216),(5,-44027725937467804),(8,9231619954630346),(10,mw22),(11,7101246118946420)]
private def b0wq : List (ℤ × Form) := [(55660103404282016,TerminalTransportSmallRowTable.r0.form),(9352448493570640,TerminalTransportSmallRowTable.r1.form),(32449629424402504,TerminalTransportSmallRowTable.r2.form),(1601626877216,TerminalTransportSmallRowTable.r3.form),(-44027725937467804,TerminalTransportSmallRowTable.r5.form),(9231619954630346,TerminalTransportSmallRowTable.r8.form),(mw22,TerminalTransportSmallRowTable.r10.form),(7101246118946420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active30 : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active30 : valid rows active30 b0w = true := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active30 b0w b0wq b0w_scan_active30).2
private def b1w : Weights := [(12,2130373835683926),(13,-12782243014103556),(14,mw23),(15,mw22),(16,mw24),(17,mw25),(18,355062305947321),(20,4260747671367852),(21,mw25)]
private def b1wq : List (ℤ × Form) := [(2130373835683926,TerminalTransportSmallRowTable.r12.form),(-12782243014103556,TerminalTransportSmallRowTable.r13.form),(mw23,TerminalTransportSmallRowTable.r14.form),(mw22,TerminalTransportSmallRowTable.r15.form),(mw24,TerminalTransportSmallRowTable.r16.form),(mw25,TerminalTransportSmallRowTable.r17.form),(355062305947321,TerminalTransportSmallRowTable.r18.form),(4260747671367852,TerminalTransportSmallRowTable.r20.form),(mw25,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active30 : scanOk active30 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active30 : valid rows active30 b1w = true := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active30 b1w b1wq b1w_scan_active30).2
private def b2w : Weights := [(29,124)]
private def b2wq : List (ℤ × Form) := [(124,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active30 : scanOk active30 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active30 : valid rows active30 b2w = true := (scan_valid_pairs rows active30 b2w b2wq b2w_scan_active30).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active30 b2w b2wq b2w_scan_active30).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    44592630011734388192 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active30, b1w_valid_active30, b2w_valid_active30⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,278300517021410080),(1,46762242467853200),(2,162248147122012520),(3,8008134386080),(5,-220138629687339020),(9,13137305320050877),(10,mw26),(11,35506230594732100)]
private def b0wq : List (ℤ × Form) := [(278300517021410080,TerminalTransportSmallRowTable.r0.form),(46762242467853200,TerminalTransportSmallRowTable.r1.form),(162248147122012520,TerminalTransportSmallRowTable.r2.form),(8008134386080,TerminalTransportSmallRowTable.r3.form),(-220138629687339020,TerminalTransportSmallRowTable.r5.form),(13137305320050877,TerminalTransportSmallRowTable.r9.form),(mw26,TerminalTransportSmallRowTable.r10.form),(35506230594732100,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active31 : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active31 : valid rows active31 b0w = true := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active31 b0w b0wq b0w_scan_active31).2
private def b1w : Weights := [(12,mw24),(13,-59650467399149928),(14,mw27),(15,mw26),(16,42607476713678520),(17,8876557648683025),(18,mw25),(20,17042990685471408),(22,44027725937467804)]
private def b1wq : List (ℤ × Form) := [(mw24,TerminalTransportSmallRowTable.r12.form),(-59650467399149928,TerminalTransportSmallRowTable.r13.form),(mw27,TerminalTransportSmallRowTable.r14.form),(mw26,TerminalTransportSmallRowTable.r15.form),(42607476713678520,TerminalTransportSmallRowTable.r16.form),(8876557648683025,TerminalTransportSmallRowTable.r17.form),(mw25,TerminalTransportSmallRowTable.r18.form),(17042990685471408,TerminalTransportSmallRowTable.r20.form),(44027725937467804,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active31 : scanOk active31 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active31 : valid rows active31 b1w = true := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active31 b1w b1wq b1w_scan_active31).2
private def b2w : Weights := [(29,620)]
private def b2wq : List (ℤ × Form) := [(620,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active31 : scanOk active31 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active31 : valid rows active31 b2w = true := (scan_valid_pairs rows active31 b2w b2wq b2w_scan_active31).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active31 b2w b2wq b2w_scan_active31).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    222961019684836257034 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active31, b1w_valid_active31, b2w_valid_active31⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,166980310212846048),(1,28057345480711920),(2,97348888273207512),(3,4804880631648),(5,-132083177812403412),(9,5680996895157136),(10,33020794453100853),(11,21303738356839260)]
private def b0wq : List (ℤ × Form) := [(166980310212846048,TerminalTransportSmallRowTable.r0.form),(28057345480711920,TerminalTransportSmallRowTable.r1.form),(97348888273207512,TerminalTransportSmallRowTable.r2.form),(4804880631648,TerminalTransportSmallRowTable.r3.form),(-132083177812403412,TerminalTransportSmallRowTable.r5.form),(5680996895157136,TerminalTransportSmallRowTable.r9.form),(33020794453100853,TerminalTransportSmallRowTable.r10.form),(21303738356839260,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active32 : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active32 : valid rows active32 b0w = true := (scan_valid_pairs rows active32 b0w b0wq b0w_scan_active32).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active32 b0w b0wq b0w_scan_active32).2
private def b1w : Weights := [(12,710124611894642),(13,-26984735251996396),(14,23434112192523186),(15,mw26),(16,25564486028207112),(17,5325934589209815),(18,1065186917841963),(20,1420249223789284),(23,11006931484366951)]
private def b1wq : List (ℤ × Form) := [(710124611894642,TerminalTransportSmallRowTable.r12.form),(-26984735251996396,TerminalTransportSmallRowTable.r13.form),(23434112192523186,TerminalTransportSmallRowTable.r14.form),(mw26,TerminalTransportSmallRowTable.r15.form),(25564486028207112,TerminalTransportSmallRowTable.r16.form),(5325934589209815,TerminalTransportSmallRowTable.r17.form),(1065186917841963,TerminalTransportSmallRowTable.r18.form),(1420249223789284,TerminalTransportSmallRowTable.r20.form),(11006931484366951,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active32 : scanOk active32 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active32 : valid rows active32 b1w = true := (scan_valid_pairs rows active32 b1w b1wq b1w_scan_active32).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active32 b1w b1wq b1w_scan_active32).2
private def b2w : Weights := [(29,372)]
private def b2wq : List (ℤ × Form) := [(372,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active32 : scanOk active32 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active32 : valid rows active32 b2w = true := (scan_valid_pairs rows active32 b2w b2wq b2w_scan_active32).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active32 b2w b2wq b2w_scan_active32).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    133772209038308007440 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active32, b1w_valid_active32, b2w_valid_active32⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,55660103404282016),(1,9352448493570640),(2,32449629424402504),(3,1601626877216),(5,-44027725937467804),(8,9231619954630346),(10,mw23),(11,7101246118946420)]
private def b0wq : List (ℤ × Form) := [(55660103404282016,TerminalTransportSmallRowTable.r0.form),(9352448493570640,TerminalTransportSmallRowTable.r1.form),(32449629424402504,TerminalTransportSmallRowTable.r2.form),(1601626877216,TerminalTransportSmallRowTable.r3.form),(-44027725937467804,TerminalTransportSmallRowTable.r5.form),(9231619954630346,TerminalTransportSmallRowTable.r8.form),(mw23,TerminalTransportSmallRowTable.r10.form),(7101246118946420,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active33 : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active33 : valid rows active33 b0w = true := (scan_valid_pairs rows active33 b0w b0wq b0w_scan_active33).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active33 b0w b0wq b0w_scan_active33).2
private def b1w : Weights := [(13,-12782243014103556),(14,mw23),(15,mw22),(16,mw24),(17,mw25),(18,355062305947321),(21,mw25)]
private def b1wq : List (ℤ × Form) := [(-12782243014103556,TerminalTransportSmallRowTable.r13.form),(mw23,TerminalTransportSmallRowTable.r14.form),(mw22,TerminalTransportSmallRowTable.r15.form),(mw24,TerminalTransportSmallRowTable.r16.form),(mw25,TerminalTransportSmallRowTable.r17.form),(355062305947321,TerminalTransportSmallRowTable.r18.form),(mw25,TerminalTransportSmallRowTable.r21.form)]
private theorem b1w_scan_active33 : scanOk active33 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active33 : valid rows active33 b1w = true := (scan_valid_pairs rows active33 b1w b1wq b1w_scan_active33).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active33 b1w b1wq b1w_scan_active33).2
private def b2w : Weights := [(24,2130373835683926),(29,124)]
private def b2wq : List (ℤ × Form) := [(2130373835683926,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active33 : scanOk active33 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active33 : valid rows active33 b2w = true := (scan_valid_pairs rows active33 b2w b2wq b2w_scan_active33).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active33 b2w b2wq b2w_scan_active33).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    44592630011734388192 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active33, b1w_valid_active33, b2w_valid_active33⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,278300517021410080),(1,46762242467853200),(2,162248147122012520),(3,8008134386080),(5,-220138629687339020),(9,13137305320050877),(10,mw27),(11,35506230594732100)]
private def b0wq : List (ℤ × Form) := [(278300517021410080,TerminalTransportSmallRowTable.r0.form),(46762242467853200,TerminalTransportSmallRowTable.r1.form),(162248147122012520,TerminalTransportSmallRowTable.r2.form),(8008134386080,TerminalTransportSmallRowTable.r3.form),(-220138629687339020,TerminalTransportSmallRowTable.r5.form),(13137305320050877,TerminalTransportSmallRowTable.r9.form),(mw27,TerminalTransportSmallRowTable.r10.form),(35506230594732100,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active34 : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active34 : valid rows active34 b0w = true := (scan_valid_pairs rows active34 b0w b0wq b0w_scan_active34).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active34 b0w b0wq b0w_scan_active34).2
private def b1w : Weights := [(13,-59650467399149928),(14,mw27),(15,mw26),(16,42607476713678520),(17,8876557648683025),(18,mw25),(22,44027725937467804)]
private def b1wq : List (ℤ × Form) := [(-59650467399149928,TerminalTransportSmallRowTable.r13.form),(mw27,TerminalTransportSmallRowTable.r14.form),(mw26,TerminalTransportSmallRowTable.r15.form),(42607476713678520,TerminalTransportSmallRowTable.r16.form),(8876557648683025,TerminalTransportSmallRowTable.r17.form),(mw25,TerminalTransportSmallRowTable.r18.form),(44027725937467804,TerminalTransportSmallRowTable.r22.form)]
private theorem b1w_scan_active34 : scanOk active34 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active34 : valid rows active34 b1w = true := (scan_valid_pairs rows active34 b1w b1wq b1w_scan_active34).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active34 b1w b1wq b1w_scan_active34).2
private def b2w : Weights := [(24,mw24),(29,620)]
private def b2wq : List (ℤ × Form) := [(mw24,TerminalTransportSmallRowTable.r24.form),(620,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active34 : scanOk active34 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active34 : valid rows active34 b2w = true := (scan_valid_pairs rows active34 b2w b2wq b2w_scan_active34).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active34 b2w b2wq b2w_scan_active34).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    222961019684836257034 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active34, b1w_valid_active34, b2w_valid_active34⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,166980310212846048),(1,28057345480711920),(2,97348888273207512),(3,4804880631648),(5,-132083177812403412),(9,5680996895157136),(10,34441043676890137),(11,21303738356839260)]
private def b0wq : List (ℤ × Form) := [(166980310212846048,TerminalTransportSmallRowTable.r0.form),(28057345480711920,TerminalTransportSmallRowTable.r1.form),(97348888273207512,TerminalTransportSmallRowTable.r2.form),(4804880631648,TerminalTransportSmallRowTable.r3.form),(-132083177812403412,TerminalTransportSmallRowTable.r5.form),(5680996895157136,TerminalTransportSmallRowTable.r9.form),(34441043676890137,TerminalTransportSmallRowTable.r10.form),(21303738356839260,TerminalTransportSmallRowTable.r11.form)]
private theorem b0w_scan_active35 : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active35 : valid rows active35 b0w = true := (scan_valid_pairs rows active35 b0w b0wq b0w_scan_active35).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active35 b0w b0wq b0w_scan_active35).2
private def b1w : Weights := [(13,-26984735251996396),(14,23434112192523186),(15,mw26),(16,25564486028207112),(17,5325934589209815),(18,1065186917841963),(23,11006931484366951)]
private def b1wq : List (ℤ × Form) := [(-26984735251996396,TerminalTransportSmallRowTable.r13.form),(23434112192523186,TerminalTransportSmallRowTable.r14.form),(mw26,TerminalTransportSmallRowTable.r15.form),(25564486028207112,TerminalTransportSmallRowTable.r16.form),(5325934589209815,TerminalTransportSmallRowTable.r17.form),(1065186917841963,TerminalTransportSmallRowTable.r18.form),(11006931484366951,TerminalTransportSmallRowTable.r23.form)]
private theorem b1w_scan_active35 : scanOk active35 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active35 : valid rows active35 b1w = true := (scan_valid_pairs rows active35 b1w b1wq b1w_scan_active35).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active35 b1w b1wq b1w_scan_active35).2
private def b2w : Weights := [(24,710124611894642),(29,372)]
private def b2wq : List (ℤ × Form) := [(710124611894642,TerminalTransportSmallRowTable.r24.form),(372,TerminalTransportSmallRowTable.r29.form)]
private theorem b2w_scan_active35 : scanOk active35 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active35 : valid rows active35 b2w = true := (scan_valid_pairs rows active35 b2w b2wq b2w_scan_active35).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active35 b2w b2wq b2w_scan_active35).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    133772209038308007440 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active35, b1w_valid_active35, b2w_valid_active35⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case35
end terminalTransportSmall
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportSmall

-- merged module BetaKernelTerminalTransportSmallRows
section Merged_BetaKernelTerminalTransportSmallRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportSmall
open TerminalTransportSmallRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportSmall.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportSmall.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportSmall.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportSmall.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportSmall.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportSmall.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportSmall.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportSmall.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportSmall.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportSmall.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportSmall.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportSmall.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportSmall.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportSmall.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportSmall.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportSmall.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportSmall.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportSmall.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((24 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((20 : ℚ) * ((x 17) + (x 19))) + ((3 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((16 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + ((184 : ℚ) * (x 4)) + ((144 : ℚ) * (x 5)) + ((0 : ℚ) * (x 7)) + ((-208 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportSmall.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportSmall.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportSmall.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportSmall.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportSmall.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportSmall.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportSmall.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalTransportSmall.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx u
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx h
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx u
  · exact predicate24 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx u
  · exact predicate24 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate25 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case12.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case13.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case14.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case15.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case16.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case17.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case18.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case19.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate27 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case20.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate27 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case21.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case22.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case23.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case24.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate28 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case25.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate28 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case26.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate28 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case27.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case28.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case29.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case30.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate29 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case31.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate29 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case32.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case33.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case34.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case35.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) (rows2 : FourthUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportSmall.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u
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
  · exact exclude_case24 x hx rows p h u
  · exact exclude_case25 x hx rows p h u
  · exact exclude_case26 x hx rows p h u
  · exact exclude_case27 x hx rows p h u
  · exact exclude_case28 x hx rows p h u
  · exact exclude_case29 x hx rows p h u
  · exact exclude_case30 x hx rows p h u
  · exact exclude_case31 x hx rows p h u
  · exact exclude_case32 x hx rows p h u
  · exact exclude_case33 x hx rows p h u
  · exact exclude_case34 x hx rows p h u
  · exact exclude_case35 x hx rows p h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportSmall

end Merged_BetaKernelTerminalTransportSmallRows
