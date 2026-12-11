import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaZeroCross
section Merged_BetaKernelAlphaZeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaZeroCrossRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-45000) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 524288 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 4 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n (-1) z z) z) z))), .eq⟩
def r17 : Row := ⟨(n 1048576 (n 0 (n 0 (n 0 (n 2 z z) z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n 2 z z) z) z) (n 0 z (n 0 (n (-2) z z) z)))), .le⟩
def r18 : Row := ⟨(n 3145728 (n 0 (n (-60) z (n (-3) z z)) (n 0 z (n 3 z z))) (n 0 (n 0 (n (-4) z z) z) (n 72 (n (-18) (n (-6) z z) z) (n 0 (n 18 z z) z)))), .le⟩
def r19 : Row := ⟨(n (-5487588728946) (n 0 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 1000000 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r23 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) (n 0 (n 2 z z) z)) (n 0 z (n 2 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 (n 4 z z) z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r26 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r27 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r28 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r29 : Row := ⟨(n (-5516487024718) (n 0 z (n 1037101 z z)) (n 1000000 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r30 : Row := ⟨(n (-5516007071693) (n 0 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 1000000 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r31 : Row := ⟨(n (-5516401470995) (n 0 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 1000000 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r32 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r33 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
end AlphaZeroCrossRowTable
namespace alphaZeroCross
open AlphaZeroCrossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,22,23,30,31,32].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,22,24,30,31,32].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,21,23,25,30,31,32].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,21,24,25,30,31,32].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,20,22,23,26,30,31,32].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,20,22,24,26,30,31,32].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,20,23,25,26,30,31,32].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,20,24,25,26,30,31,32].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [19,20,22,23,27,30,31,32].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [19,20,22,24,27,30,31,32].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [19,20,23,25,27,30,31,32].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [19,20,24,25,27,30,31,32].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [19,21,22,23,28,30,31,32].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [19,21,22,24,28,30,31,32].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [19,21,23,25,28,30,31,32].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [19,21,24,25,28,30,31,32].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [19,22,23,26,28,30,31,32].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [19,22,24,26,28,30,31,32].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [19,23,25,26,28,30,31,32].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [19,24,25,26,28,30,31,32].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [19,22,23,27,28,30,31,32].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [19,22,24,27,28,30,31,32].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [19,23,25,27,28,30,31,32].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [19,24,25,27,28,30,31,32].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,29,30,31,32].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,29,30,31,32].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,29,30,31,32].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,29,30,31,32].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,29,30,31,32].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,29,30,31,32].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,29,30,31,32].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,29,30,31,32].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,29,30,31,32].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,29,30,31,32].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,29,30,31,32].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,29,30,31,32].contains i
def active36 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,29,30,31,32].contains i
def active37 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,29,30,31,32].contains i
def active38 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,29,30,31,32].contains i
def active39 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,29,30,31,32].contains i
def active40 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,29,30,31,32].contains i
def active41 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,29,30,31,32].contains i
def active42 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,29,30,31,32].contains i
def active43 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,29,30,31,32].contains i
def active44 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,29,30,31,32].contains i
def active45 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,29,30,31,32].contains i
def active46 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,29,30,31,32].contains i
def active47 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,29,30,31,32].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,2588805000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(21,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,2588805000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(21,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,2588805000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(21,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,2588805000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(21,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(10,862935000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(26,1725870000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(862935000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(10,862935000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(26,1725870000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(862935000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(10,862935000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(26,1725870000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(862935000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(10,862935000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(26,1725870000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(862935000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,1725870000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(27,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(1725870000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,1725870000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(27,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(1725870000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,1725870000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(27,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(1725870000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,1725870000000),(11,2588805000000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(20,862935000000),(27,431467500000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(1725870000000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(862935000000,AlphaZeroCrossRowTable.r20.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,1294402500000),(11,2588805000000),(12,431467500000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(21,431467500000),(28,862935000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(1294402500000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(862935000000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(10,1294402500000),(11,2588805000000),(12,431467500000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(21,431467500000),(28,862935000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(1294402500000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r21.form),(862935000000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(11,2588805000000),(12,431467500000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(23,431467500000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r23.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(11,2588805000000),(12,215733750000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(24,215733750000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(215733750000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(215733750000,AlphaZeroCrossRowTable.r24.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(11,2804538750000),(12,215733750000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(22,215733750000),(26,1725870000000),(28,647201250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(2804538750000,AlphaZeroCrossRowTable.r11.form),(215733750000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(215733750000,AlphaZeroCrossRowTable.r22.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(647201250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(11,2804538750000),(12,215733750000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(22,215733750000),(26,1725870000000),(28,647201250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(2804538750000,AlphaZeroCrossRowTable.r11.form),(215733750000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(215733750000,AlphaZeroCrossRowTable.r22.form),(1725870000000,AlphaZeroCrossRowTable.r26.form),(647201250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(11,2588805000000),(12,431467500000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(23,431467500000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r23.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(11,2588805000000),(12,215733750000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(24,215733750000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(215733750000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(215733750000,AlphaZeroCrossRowTable.r24.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,431467500000),(11,2588805000000),(12,431467500000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(27,431467500000),(28,862935000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(431467500000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(862935000000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(9,431467500000),(10,431467500000),(11,2588805000000),(12,431467500000),(13,431467500000),(14,1725870000000),(15,431467500000),(17,431467500000),(18,143822500000),(19,284566),(27,431467500000),(28,862935000000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(431467500000,AlphaZeroCrossRowTable.r9.form),(431467500000,AlphaZeroCrossRowTable.r10.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(431467500000,AlphaZeroCrossRowTable.r13.form),(1725870000000,AlphaZeroCrossRowTable.r14.form),(431467500000,AlphaZeroCrossRowTable.r15.form),(431467500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r27.form),(862935000000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 9885209030639147 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,143822500000),(11,2588805000000),(12,431467500000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(23,431467500000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(143822500000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(431467500000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(431467500000,AlphaZeroCrossRowTable.r23.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,8650596441501),(2,3749546968422),(4,20486689221),(5,-6615835000000),(6,8629350000000),(8,575290000000),(11,2588805000000),(12,215733750000),(13,1725870000000),(16,-862935000000),(17,1294402500000),(18,143822500000),(19,284566),(24,215733750000),(25,215733750000),(28,1510136250000),(30,6331269)]
private def b0wq : List (ℤ × Form) := [(8650596441501,AlphaZeroCrossRowTable.r0.form),(3749546968422,AlphaZeroCrossRowTable.r2.form),(20486689221,AlphaZeroCrossRowTable.r4.form),(-6615835000000,AlphaZeroCrossRowTable.r5.form),(8629350000000,AlphaZeroCrossRowTable.r6.form),(575290000000,AlphaZeroCrossRowTable.r8.form),(2588805000000,AlphaZeroCrossRowTable.r11.form),(215733750000,AlphaZeroCrossRowTable.r12.form),(1725870000000,AlphaZeroCrossRowTable.r13.form),(-862935000000,AlphaZeroCrossRowTable.r16.form),(1294402500000,AlphaZeroCrossRowTable.r17.form),(143822500000,AlphaZeroCrossRowTable.r18.form),(284566,AlphaZeroCrossRowTable.r19.form),(215733750000,AlphaZeroCrossRowTable.r24.form),(215733750000,AlphaZeroCrossRowTable.r25.form),(1510136250000,AlphaZeroCrossRowTable.r28.form),(6331269,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 9885640498139147 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,9000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(21,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,9000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(21,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,9000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(21,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,9000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(21,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(10,3000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(26,6000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(3000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(6000000,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(10,3000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(26,6000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(3000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(6000000,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(10,3000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(26,6000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(3000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(6000000,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(10,3000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(26,6000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(3000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(6000000,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,6000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(27,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(6000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,6000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(27,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(6000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,6000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(27,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(6000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,6000000),(11,9000000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(20,3000000),(27,1500000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(6000000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(3000000,AlphaZeroCrossRowTable.r20.form),(1500000,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,4500000),(11,9000000),(12,1500000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(21,1500000),(28,3000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(4500000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r21.form),(3000000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(10,4500000),(11,9000000),(12,1500000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(21,1500000),(28,3000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(4500000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r21.form),(3000000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(11,9000000),(12,1500000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(23,1500000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r23.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(11,9000000),(12,750000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(24,750000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(750000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(750000,AlphaZeroCrossRowTable.r24.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(11,9750000),(12,750000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(22,750000),(26,6000000),(28,2250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(9750000,AlphaZeroCrossRowTable.r11.form),(750000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(750000,AlphaZeroCrossRowTable.r22.form),(6000000,AlphaZeroCrossRowTable.r26.form),(2250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(11,9750000),(12,750000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(22,750000),(26,6000000),(28,2250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(9750000,AlphaZeroCrossRowTable.r11.form),(750000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(750000,AlphaZeroCrossRowTable.r22.form),(6000000,AlphaZeroCrossRowTable.r26.form),(2250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(11,9000000),(12,1500000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(23,1500000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r23.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(11,9000000),(12,750000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(24,750000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(750000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(750000,AlphaZeroCrossRowTable.r24.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,1500000),(11,9000000),(12,1500000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(27,1500000),(28,3000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(1500000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r27.form),(3000000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(9,1500000),(10,1500000),(11,9000000),(12,1500000),(13,1500000),(14,6000000),(15,1500000),(17,1500000),(18,500000),(27,1500000),(28,3000000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(1500000,AlphaZeroCrossRowTable.r9.form),(1500000,AlphaZeroCrossRowTable.r10.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(1500000,AlphaZeroCrossRowTable.r13.form),(6000000,AlphaZeroCrossRowTable.r14.form),(1500000,AlphaZeroCrossRowTable.r15.form),(1500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r27.form),(3000000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 9456851061 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,500000),(11,9000000),(12,1500000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(23,1500000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(500000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(1500000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(1500000,AlphaZeroCrossRowTable.r23.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,32848397),(1,1422830),(2,13405283),(3,23),(5,-23000000),(6,30000000),(8,2000000),(11,9000000),(12,750000),(13,6000000),(16,-3000000),(17,4500000),(18,500000),(24,750000),(25,750000),(28,5250000),(30,23)]
private def b0wq : List (ℤ × Form) := [(32848397,AlphaZeroCrossRowTable.r0.form),(1422830,AlphaZeroCrossRowTable.r1.form),(13405283,AlphaZeroCrossRowTable.r2.form),(23,AlphaZeroCrossRowTable.r3.form),(-23000000,AlphaZeroCrossRowTable.r5.form),(30000000,AlphaZeroCrossRowTable.r6.form),(2000000,AlphaZeroCrossRowTable.r8.form),(9000000,AlphaZeroCrossRowTable.r11.form),(750000,AlphaZeroCrossRowTable.r12.form),(6000000,AlphaZeroCrossRowTable.r13.form),(-3000000,AlphaZeroCrossRowTable.r16.form),(4500000,AlphaZeroCrossRowTable.r17.form),(500000,AlphaZeroCrossRowTable.r18.form),(750000,AlphaZeroCrossRowTable.r24.form),(750000,AlphaZeroCrossRowTable.r25.form),(5250000,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 9458351061 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
end alphaZeroCross
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaZeroCross

-- merged module BetaKernelAlphaZeroCrossRows
section Merged_BetaKernelAlphaZeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaZeroCross
open AlphaZeroCrossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaZeroCross.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaZeroCross.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaZeroCross.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaZeroCross.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (45000 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaZeroCross.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaZeroCross.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaZeroCross.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433453 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaZeroCross.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaZeroCross.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaZeroCross.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaZeroCross.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaZeroCross.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaZeroCross.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaZeroCross.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaZeroCross.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaZeroCross.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 20) = ((x 18) + ((2 : ℚ) * (x 16))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaZeroCross.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((524288 : ℚ) + (x 15) + (x 16)) - ((x 11) / (2 : ℚ))) ≤ (x 22))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaZeroCross.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((3 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((18 : ℚ) * (x 22))) ≤ (((18 : ℚ) * (x 10)) + ((4 : ℚ) * (x 8)) + ((6 : ℚ) * (x 18)) + ((60 : ℚ) * (x 3)) + ((-72 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaZeroCross.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(5487588728946 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((-(72015 : ℚ)) * (x 4))) + ((-(72015 : ℚ)) * (x 5))) + ((-(1572315 : ℚ)) * (x 6))) + ((-(72015 : ℚ)) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaZeroCross.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaZeroCross.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaZeroCross.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaZeroCross.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaZeroCross.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaZeroCross.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaZeroCross.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaZeroCross.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaZeroCross.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaZeroCross.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := ((((((-(5516487024718 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((1359185 : ℚ) * (x 4))) + ((1037101 : ℚ) * (x 5))) + ((-(1782624 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaZeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(5516007071693 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2732539 : ℚ) * (x 4))) + ((1366210 : ℚ) * (x 5))) + ((-(982379 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaZeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := (((((((-(5516401470995 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2739543 : ℚ) * (x 4))) + ((1369712 : ℚ) * (x 5))) + ((-(879121 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaZeroCross.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]
def Predicate32 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.alphaZeroCross.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]
def Predicate33 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.alphaZeroCross.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := (Predicate19 x ∨ Predicate29 x) ∧ Predicate30 x ∧ Predicate31 x ∧ Predicate32 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate28 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate26 x ∨ Predicate27 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate25 x
def SecondPlaneUpper (x : ℕ → ℚ) : Prop := Predicate23 x ∨ Predicate24 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active0] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active1] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active2] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active3] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active4] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active5] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active6] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active7] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active8] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active9] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active10] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active11] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active12] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active13] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active14] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active15] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active16] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active17] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active18] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active19] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active20] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active21] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active22] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active23] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active24] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active25] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active26] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active27] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active28] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active29] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active30] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active31] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active32] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active33] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active34] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active35] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active36] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active37] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active38] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active39] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active40] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active41] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active42] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active43] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active44] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active45] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active46] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2

private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (pu0 : Predicate30 x) (pu1 : Predicate31 x) (pu2 : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active47] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
  · exact predicate30 x hx pu0
  · exact predicate31 x hx pu1
  · exact predicate32 x hx pu2
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : PolarUpper x) (rows4 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaZeroCross.Holds x i.val by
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
  rcases rows0 with ⟨p|p, pu0, pu1, pu2⟩ <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w
  · exact exclude_case0 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case1 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case2 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case3 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case4 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case5 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case6 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case7 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case8 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case9 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case10 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case11 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case12 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case13 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case14 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case15 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case16 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case17 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case18 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case19 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case20 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case21 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case22 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case23 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case24 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case25 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case26 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case27 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case28 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case29 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case30 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case31 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case32 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case33 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case34 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case35 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case36 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case37 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case38 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case39 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case40 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case41 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case42 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case43 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case44 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case45 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case46 x hx rows p pu0 pu1 pu2 h u v w
  · exact exclude_case47 x hx rows p pu0 pu1 pu2 h u v w
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaZeroCross

end Merged_BetaKernelAlphaZeroCrossRows
