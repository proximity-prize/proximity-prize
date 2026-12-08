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
def r4 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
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
def r18 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r22 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r23 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r24 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r27 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r28 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r29 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r30 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(10,84),(11,80),(12,4),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(20,8),(21,8)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(84,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(4,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(8,AlphaNonzeroCrossRowTable.r20.form),(8,AlphaNonzeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,8),(10,84),(11,80),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(20,8),(22,4)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r9.form),(84,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(8,AlphaNonzeroCrossRowTable.r20.form),(4,AlphaNonzeroCrossRowTable.r22.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(8,8),(10,52),(11,80),(12,4),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(21,8),(23,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r8.form),(52,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(4,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(8,AlphaNonzeroCrossRowTable.r21.form),(32,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(8,8),(9,8),(10,52),(11,80),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(22,4),(23,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r8.form),(8,AlphaNonzeroCrossRowTable.r9.form),(52,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(4,AlphaNonzeroCrossRowTable.r22.form),(32,AlphaNonzeroCrossRowTable.r23.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,8),(10,68),(11,80),(12,4),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(21,8),(24,8)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r9.form),(68,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(4,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(8,AlphaNonzeroCrossRowTable.r21.form),(8,AlphaNonzeroCrossRowTable.r24.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,16),(10,68),(11,80),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(19,32),(22,4),(24,8)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(16,AlphaNonzeroCrossRowTable.r9.form),(68,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(32,AlphaNonzeroCrossRowTable.r19.form),(4,AlphaNonzeroCrossRowTable.r22.form),(8,AlphaNonzeroCrossRowTable.r24.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 171159155 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(10,36),(11,80),(12,20),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(20,8),(21,8),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(36,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(20,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(8,AlphaNonzeroCrossRowTable.r20.form),(8,AlphaNonzeroCrossRowTable.r21.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,8),(10,36),(11,80),(12,16),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(20,8),(22,4),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r9.form),(36,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(16,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(8,AlphaNonzeroCrossRowTable.r20.form),(4,AlphaNonzeroCrossRowTable.r22.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(8,8),(10,4),(11,80),(12,20),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(21,8),(23,32),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r8.form),(4,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(20,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(8,AlphaNonzeroCrossRowTable.r21.form),(32,AlphaNonzeroCrossRowTable.r23.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(8,8),(9,8),(10,4),(11,80),(12,16),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(22,4),(23,32),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r8.form),(8,AlphaNonzeroCrossRowTable.r9.form),(4,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(16,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(4,AlphaNonzeroCrossRowTable.r22.form),(32,AlphaNonzeroCrossRowTable.r23.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,8),(10,20),(11,80),(12,20),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(21,8),(24,8),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(8,AlphaNonzeroCrossRowTable.r9.form),(20,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(20,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(8,AlphaNonzeroCrossRowTable.r21.form),(8,AlphaNonzeroCrossRowTable.r24.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,2676),(4,160),(6,-160),(7,216),(9,16),(10,20),(11,80),(12,16),(13,-8),(14,32),(15,8),(16,8),(17,16),(18,1),(22,4),(24,8),(25,32)]
private def b0wq : List (ℤ × Form) := [(2676,AlphaNonzeroCrossRowTable.r2.form),(160,AlphaNonzeroCrossRowTable.r4.form),(-160,AlphaNonzeroCrossRowTable.r6.form),(216,AlphaNonzeroCrossRowTable.r7.form),(16,AlphaNonzeroCrossRowTable.r9.form),(20,AlphaNonzeroCrossRowTable.r10.form),(80,AlphaNonzeroCrossRowTable.r11.form),(16,AlphaNonzeroCrossRowTable.r12.form),(-8,AlphaNonzeroCrossRowTable.r13.form),(32,AlphaNonzeroCrossRowTable.r14.form),(8,AlphaNonzeroCrossRowTable.r15.form),(8,AlphaNonzeroCrossRowTable.r16.form),(16,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(4,AlphaNonzeroCrossRowTable.r22.form),(8,AlphaNonzeroCrossRowTable.r24.form),(32,AlphaNonzeroCrossRowTable.r25.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 171159139 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(10,1659),(11,1580),(12,79),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(20,158),(21,158),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(1659,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(79,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(158,AlphaNonzeroCrossRowTable.r20.form),(158,AlphaNonzeroCrossRowTable.r21.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,158),(10,1659),(11,1580),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(20,158),(22,79),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r9.form),(1659,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(158,AlphaNonzeroCrossRowTable.r20.form),(79,AlphaNonzeroCrossRowTable.r22.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(8,158),(10,1027),(11,1580),(12,79),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(21,158),(23,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r8.form),(1027,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(79,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(158,AlphaNonzeroCrossRowTable.r21.form),(632,AlphaNonzeroCrossRowTable.r23.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(8,158),(9,158),(10,1027),(11,1580),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(22,79),(23,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r8.form),(158,AlphaNonzeroCrossRowTable.r9.form),(1027,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(79,AlphaNonzeroCrossRowTable.r22.form),(632,AlphaNonzeroCrossRowTable.r23.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,158),(10,1343),(11,1580),(12,79),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(21,158),(24,158),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r9.form),(1343,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(79,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(158,AlphaNonzeroCrossRowTable.r21.form),(158,AlphaNonzeroCrossRowTable.r24.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,316),(10,1343),(11,1580),(13,-158),(14,632),(15,158),(16,158),(17,316),(19,632),(22,79),(24,158),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(316,AlphaNonzeroCrossRowTable.r9.form),(1343,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(632,AlphaNonzeroCrossRowTable.r19.form),(79,AlphaNonzeroCrossRowTable.r22.form),(158,AlphaNonzeroCrossRowTable.r24.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 3423251221 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(10,711),(11,1580),(12,395),(13,-158),(14,632),(15,158),(16,158),(17,316),(20,158),(21,158),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(711,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(395,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(158,AlphaNonzeroCrossRowTable.r20.form),(158,AlphaNonzeroCrossRowTable.r21.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,158),(10,711),(11,1580),(12,316),(13,-158),(14,632),(15,158),(16,158),(17,316),(20,158),(22,79),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r9.form),(711,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(316,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(158,AlphaNonzeroCrossRowTable.r20.form),(79,AlphaNonzeroCrossRowTable.r22.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(8,158),(10,79),(11,1580),(12,395),(13,-158),(14,632),(15,158),(16,158),(17,316),(21,158),(23,632),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r8.form),(79,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(395,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(158,AlphaNonzeroCrossRowTable.r21.form),(632,AlphaNonzeroCrossRowTable.r23.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(8,158),(9,158),(10,79),(11,1580),(12,316),(13,-158),(14,632),(15,158),(16,158),(17,316),(22,79),(23,632),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r8.form),(158,AlphaNonzeroCrossRowTable.r9.form),(79,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(316,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(79,AlphaNonzeroCrossRowTable.r22.form),(632,AlphaNonzeroCrossRowTable.r23.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,158),(10,395),(11,1580),(12,395),(13,-158),(14,632),(15,158),(16,158),(17,316),(21,158),(24,158),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(158,AlphaNonzeroCrossRowTable.r9.form),(395,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(395,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(158,AlphaNonzeroCrossRowTable.r21.form),(158,AlphaNonzeroCrossRowTable.r24.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(2,53456),(4,3200),(5,20),(6,-3200),(7,4286),(9,316),(10,395),(11,1580),(12,316),(13,-158),(14,632),(15,158),(16,158),(17,316),(22,79),(24,158),(25,632),(26,20)]
private def b0wq : List (ℤ × Form) := [(53456,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(20,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4286,AlphaNonzeroCrossRowTable.r7.form),(316,AlphaNonzeroCrossRowTable.r9.form),(395,AlphaNonzeroCrossRowTable.r10.form),(1580,AlphaNonzeroCrossRowTable.r11.form),(316,AlphaNonzeroCrossRowTable.r12.form),(-158,AlphaNonzeroCrossRowTable.r13.form),(632,AlphaNonzeroCrossRowTable.r14.form),(158,AlphaNonzeroCrossRowTable.r15.form),(158,AlphaNonzeroCrossRowTable.r16.form),(316,AlphaNonzeroCrossRowTable.r17.form),(79,AlphaNonzeroCrossRowTable.r22.form),(158,AlphaNonzeroCrossRowTable.r24.form),(632,AlphaNonzeroCrossRowTable.r25.form),(20,AlphaNonzeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 3423250905 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(10,45474689556406299),(11,43309228148958380),(12,2165461407447919),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(20,4330922814895838),(21,4330922814895838),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(45474689556406299,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(2165461407447919,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(4330922814895838,AlphaNonzeroCrossRowTable.r20.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,4330922814895838),(10,45474689556406299),(11,43309228148958380),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(20,4330922814895838),(22,2165461407447919),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(45474689556406299,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(4330922814895838,AlphaNonzeroCrossRowTable.r20.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(8,4330922814895838),(10,28150998296822947),(11,43309228148958380),(12,2165461407447919),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(21,4330922814895838),(23,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r8.form),(28150998296822947,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(2165461407447919,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(17323691259583352,AlphaNonzeroCrossRowTable.r23.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(8,4330922814895838),(9,4330922814895838),(10,28150998296822947),(11,43309228148958380),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(22,2165461407447919),(23,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r8.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(28150998296822947,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(17323691259583352,AlphaNonzeroCrossRowTable.r23.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,4330922814895838),(10,36812843926614623),(11,43309228148958380),(12,2165461407447919),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(21,4330922814895838),(24,4330922814895838),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(36812843926614623,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(2165461407447919,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(4330922814895838,AlphaNonzeroCrossRowTable.r24.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,8661845629791676),(10,36812843926614623),(11,43309228148958380),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(19,17323691259583352),(22,2165461407447919),(24,4330922814895838),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(8661845629791676,AlphaNonzeroCrossRowTable.r9.form),(36812843926614623,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(17323691259583352,AlphaNonzeroCrossRowTable.r19.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(4330922814895838,AlphaNonzeroCrossRowTable.r24.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 159895657920560907105 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(10,19489152667031271),(11,43309228148958380),(12,10827307037239595),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(20,4330922814895838),(21,4330922814895838),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(19489152667031271,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(10827307037239595,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(4330922814895838,AlphaNonzeroCrossRowTable.r20.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,4330922814895838),(10,19489152667031271),(11,43309228148958380),(12,8661845629791676),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(20,4330922814895838),(22,2165461407447919),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(19489152667031271,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(8661845629791676,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(4330922814895838,AlphaNonzeroCrossRowTable.r20.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(8,4330922814895838),(10,2165461407447919),(11,43309228148958380),(12,10827307037239595),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(21,4330922814895838),(23,17323691259583352),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r8.form),(2165461407447919,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(10827307037239595,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(17323691259583352,AlphaNonzeroCrossRowTable.r23.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(8,4330922814895838),(9,4330922814895838),(10,2165461407447919),(11,43309228148958380),(12,8661845629791676),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(22,2165461407447919),(23,17323691259583352),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r8.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(2165461407447919,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(8661845629791676,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(17323691259583352,AlphaNonzeroCrossRowTable.r23.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,4330922814895838),(10,10827307037239595),(11,43309228148958380),(12,10827307037239595),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(21,4330922814895838),(24,4330922814895838),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(4330922814895838,AlphaNonzeroCrossRowTable.r9.form),(10827307037239595,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(10827307037239595,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(4330922814895838,AlphaNonzeroCrossRowTable.r21.form),(4330922814895838,AlphaNonzeroCrossRowTable.r24.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,174754114883565400),(1,13723380320659120),(2,36128371814408194),(3,127127463120),(5,-116934916002187626),(6,147251375706458492),(9,8661845629791676),(10,10827307037239595),(11,43309228148958380),(12,8661845629791676),(13,-4330922814895838),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(17,8661845629791676),(22,2165461407447919),(24,4330922814895838),(25,17323691259583352),(27,27)]
private def b0wq : List (ℤ × Form) := [(174754114883565400,AlphaNonzeroCrossRowTable.r0.form),(13723380320659120,AlphaNonzeroCrossRowTable.r1.form),(36128371814408194,AlphaNonzeroCrossRowTable.r2.form),(127127463120,AlphaNonzeroCrossRowTable.r3.form),(-116934916002187626,AlphaNonzeroCrossRowTable.r5.form),(147251375706458492,AlphaNonzeroCrossRowTable.r6.form),(8661845629791676,AlphaNonzeroCrossRowTable.r9.form),(10827307037239595,AlphaNonzeroCrossRowTable.r10.form),(43309228148958380,AlphaNonzeroCrossRowTable.r11.form),(8661845629791676,AlphaNonzeroCrossRowTable.r12.form),(-4330922814895838,AlphaNonzeroCrossRowTable.r13.form),(17323691259583352,AlphaNonzeroCrossRowTable.r14.form),(4330922814895838,AlphaNonzeroCrossRowTable.r15.form),(4330922814895838,AlphaNonzeroCrossRowTable.r16.form),(8661845629791676,AlphaNonzeroCrossRowTable.r17.form),(2165461407447919,AlphaNonzeroCrossRowTable.r22.form),(4330922814895838,AlphaNonzeroCrossRowTable.r24.form),(17323691259583352,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 159886996074931115429 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(10,5052742773715812),(11,4812135974967440),(12,240606798748372),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(20,481213597496744),(21,481213597496744),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(5052742773715812,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(240606798748372,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(481213597496744,AlphaNonzeroCrossRowTable.r20.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,481213597496744),(10,5052742773715812),(11,4812135974967440),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(20,481213597496744),(22,240606798748372),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(5052742773715812,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(481213597496744,AlphaNonzeroCrossRowTable.r20.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(8,481213597496744),(10,3127888383728836),(11,4812135974967440),(12,240606798748372),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(21,481213597496744),(23,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r8.form),(3127888383728836,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(240606798748372,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(1924854389986976,AlphaNonzeroCrossRowTable.r23.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(8,481213597496744),(9,481213597496744),(10,3127888383728836),(11,4812135974967440),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(22,240606798748372),(23,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r8.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(3127888383728836,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(1924854389986976,AlphaNonzeroCrossRowTable.r23.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,481213597496744),(10,4090315578722324),(11,4812135974967440),(12,240606798748372),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(21,481213597496744),(24,481213597496744),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(4090315578722324,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(240606798748372,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(481213597496744,AlphaNonzeroCrossRowTable.r24.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,962427194993488),(10,4090315578722324),(11,4812135974967440),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(19,1924854389986976),(22,240606798748372),(24,481213597496744),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(962427194993488,AlphaNonzeroCrossRowTable.r9.form),(4090315578722324,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(1924854389986976,AlphaNonzeroCrossRowTable.r19.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(481213597496744,AlphaNonzeroCrossRowTable.r24.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 17860709713280523678 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(10,2165461188735348),(11,4812135974967440),(12,1203033993741860),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(20,481213597496744),(21,481213597496744),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(2165461188735348,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(1203033993741860,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(481213597496744,AlphaNonzeroCrossRowTable.r20.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,481213597496744),(10,2165461188735348),(11,4812135974967440),(12,962427194993488),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(20,481213597496744),(22,240606798748372),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(2165461188735348,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(962427194993488,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(481213597496744,AlphaNonzeroCrossRowTable.r20.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(8,481213597496744),(10,240606798748372),(11,4812135974967440),(12,1203033993741860),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(21,481213597496744),(23,1924854389986976),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r8.form),(240606798748372,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(1203033993741860,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(1924854389986976,AlphaNonzeroCrossRowTable.r23.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(8,481213597496744),(9,481213597496744),(10,240606798748372),(11,4812135974967440),(12,962427194993488),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(22,240606798748372),(23,1924854389986976),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r8.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(240606798748372,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(962427194993488,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(1924854389986976,AlphaNonzeroCrossRowTable.r23.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,481213597496744),(10,1203033993741860),(11,4812135974967440),(12,1203033993741860),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(21,481213597496744),(24,481213597496744),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(481213597496744,AlphaNonzeroCrossRowTable.r9.form),(1203033993741860,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(1203033993741860,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(481213597496744,AlphaNonzeroCrossRowTable.r21.form),(481213597496744,AlphaNonzeroCrossRowTable.r24.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,19417135097476966),(1,1524833064282406),(2,4014789828834652),(3,27307931040),(5,-12992767132412088),(6,16361262314889296),(9,962427194993488),(10,1203033993741860),(11,4812135974967440),(12,962427194993488),(13,-481213597496744),(14,1924854389986976),(15,481213597496744),(16,481213597496744),(17,962427194993488),(22,240606798748372),(24,481213597496744),(25,1924854389986976),(28,3)]
private def b0wq : List (ℤ × Form) := [(19417135097476966,AlphaNonzeroCrossRowTable.r0.form),(1524833064282406,AlphaNonzeroCrossRowTable.r1.form),(4014789828834652,AlphaNonzeroCrossRowTable.r2.form),(27307931040,AlphaNonzeroCrossRowTable.r3.form),(-12992767132412088,AlphaNonzeroCrossRowTable.r5.form),(16361262314889296,AlphaNonzeroCrossRowTable.r6.form),(962427194993488,AlphaNonzeroCrossRowTable.r9.form),(1203033993741860,AlphaNonzeroCrossRowTable.r10.form),(4812135974967440,AlphaNonzeroCrossRowTable.r11.form),(962427194993488,AlphaNonzeroCrossRowTable.r12.form),(-481213597496744,AlphaNonzeroCrossRowTable.r13.form),(1924854389986976,AlphaNonzeroCrossRowTable.r14.form),(481213597496744,AlphaNonzeroCrossRowTable.r15.form),(481213597496744,AlphaNonzeroCrossRowTable.r16.form),(962427194993488,AlphaNonzeroCrossRowTable.r17.form),(240606798748372,AlphaNonzeroCrossRowTable.r22.form),(481213597496744,AlphaNonzeroCrossRowTable.r24.form),(1924854389986976,AlphaNonzeroCrossRowTable.r25.form),(3,AlphaNonzeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 17859747286085530190 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(10,30316459689112569),(11,28872818751535780),(12,1443640937576789),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(20,2887281875153578),(21,2887281875153578),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(30316459689112569,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(1443640937576789,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(2887281875153578,AlphaNonzeroCrossRowTable.r20.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active48 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,2887281875153578),(10,30316459689112569),(11,28872818751535780),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(20,2887281875153578),(22,1443640937576789),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(30316459689112569,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(2887281875153578,AlphaNonzeroCrossRowTable.r20.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active49 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(8,2887281875153578),(10,18767332188498257),(11,28872818751535780),(12,1443640937576789),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(21,2887281875153578),(23,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r8.form),(18767332188498257,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(1443640937576789,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(11549127500614312,AlphaNonzeroCrossRowTable.r23.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active50 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(8,2887281875153578),(9,2887281875153578),(10,18767332188498257),(11,28872818751535780),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(22,1443640937576789),(23,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r8.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(18767332188498257,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(11549127500614312,AlphaNonzeroCrossRowTable.r23.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active51 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,2887281875153578),(10,24541895938805413),(11,28872818751535780),(12,1443640937576789),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(21,2887281875153578),(24,2887281875153578),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(24541895938805413,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(1443640937576789,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(2887281875153578,AlphaNonzeroCrossRowTable.r24.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active52 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,5774563750307156),(10,24541895938805413),(11,28872818751535780),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(19,11549127500614312),(22,1443640937576789),(24,2887281875153578),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(5774563750307156,AlphaNonzeroCrossRowTable.r9.form),(24541895938805413,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(11549127500614312,AlphaNonzeroCrossRowTable.r19.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(2887281875153578,AlphaNonzeroCrossRowTable.r24.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active53 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b0w b0wq 106597105226515005849 x hx h (by decide)
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(10,12992768438191101),(11,28872818751535780),(12,7218204687883945),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(20,2887281875153578),(21,2887281875153578),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(12992768438191101,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(7218204687883945,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(2887281875153578,AlphaNonzeroCrossRowTable.r20.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active54 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,2887281875153578),(10,12992768438191101),(11,28872818751535780),(12,5774563750307156),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(20,2887281875153578),(22,1443640937576789),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(12992768438191101,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(5774563750307156,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(2887281875153578,AlphaNonzeroCrossRowTable.r20.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active55 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(8,2887281875153578),(10,1443640937576789),(11,28872818751535780),(12,7218204687883945),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(21,2887281875153578),(23,11549127500614312),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r8.form),(1443640937576789,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(7218204687883945,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(11549127500614312,AlphaNonzeroCrossRowTable.r23.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active56 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(8,2887281875153578),(9,2887281875153578),(10,1443640937576789),(11,28872818751535780),(12,5774563750307156),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(22,1443640937576789),(23,11549127500614312),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r8.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(1443640937576789,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(5774563750307156,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(11549127500614312,AlphaNonzeroCrossRowTable.r23.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active57 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,2887281875153578),(10,7218204687883945),(11,28872818751535780),(12,7218204687883945),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(21,2887281875153578),(24,2887281875153578),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(2887281875153578,AlphaNonzeroCrossRowTable.r9.form),(7218204687883945,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(7218204687883945,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(2887281875153578,AlphaNonzeroCrossRowTable.r21.form),(2887281875153578,AlphaNonzeroCrossRowTable.r24.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active58 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b0w : Weights := [(0,116502743197458818),(1,9148920209198378),(2,24085581197562524),(3,84751642080),(5,-77956610629146606),(6,98167583755221652),(9,5774563750307156),(10,7218204687883945),(11,28872818751535780),(12,5774563750307156),(13,-2887281875153578),(14,11549127500614312),(15,2887281875153578),(16,2887281875153578),(17,5774563750307156),(22,1443640937576789),(24,2887281875153578),(25,11549127500614312),(29,9)]
private def b0wq : List (ℤ × Form) := [(116502743197458818,AlphaNonzeroCrossRowTable.r0.form),(9148920209198378,AlphaNonzeroCrossRowTable.r1.form),(24085581197562524,AlphaNonzeroCrossRowTable.r2.form),(84751642080,AlphaNonzeroCrossRowTable.r3.form),(-77956610629146606,AlphaNonzeroCrossRowTable.r5.form),(98167583755221652,AlphaNonzeroCrossRowTable.r6.form),(5774563750307156,AlphaNonzeroCrossRowTable.r9.form),(7218204687883945,AlphaNonzeroCrossRowTable.r10.form),(28872818751535780,AlphaNonzeroCrossRowTable.r11.form),(5774563750307156,AlphaNonzeroCrossRowTable.r12.form),(-2887281875153578,AlphaNonzeroCrossRowTable.r13.form),(11549127500614312,AlphaNonzeroCrossRowTable.r14.form),(2887281875153578,AlphaNonzeroCrossRowTable.r15.form),(2887281875153578,AlphaNonzeroCrossRowTable.r16.form),(5774563750307156,AlphaNonzeroCrossRowTable.r17.form),(1443640937576789,AlphaNonzeroCrossRowTable.r22.form),(2887281875153578,AlphaNonzeroCrossRowTable.r24.form),(11549127500614312,AlphaNonzeroCrossRowTable.r25.form),(9,AlphaNonzeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active59 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b0w b0wq 106591330662764698693 x hx h (by decide)
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(10,90949369881409725),(11,86618447506104500),(12,4330922375305225),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(20,8661844750610450),(21,8661844750610450),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(90949369881409725,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(4330922375305225,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(8661844750610450,AlphaNonzeroCrossRowTable.r20.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active60 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,8661844750610450),(10,90949369881409725),(11,86618447506104500),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(20,8661844750610450),(22,4330922375305225),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(90949369881409725,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(8661844750610450,AlphaNonzeroCrossRowTable.r20.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active61 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(8,8661844750610450),(10,56301990878967925),(11,86618447506104500),(12,4330922375305225),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(21,8661844750610450),(23,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r8.form),(56301990878967925,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(4330922375305225,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(34647379002441800,AlphaNonzeroCrossRowTable.r23.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active62 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(8,8661844750610450),(9,8661844750610450),(10,56301990878967925),(11,86618447506104500),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(22,4330922375305225),(23,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r8.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(56301990878967925,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(34647379002441800,AlphaNonzeroCrossRowTable.r23.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active63 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,8661844750610450),(10,73625680380188825),(11,86618447506104500),(12,4330922375305225),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(21,8661844750610450),(24,8661844750610450),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(73625680380188825,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(4330922375305225,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(8661844750610450,AlphaNonzeroCrossRowTable.r24.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active64 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,17323689501220900),(10,73625680380188825),(11,86618447506104500),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(19,34647379002441800),(22,4330922375305225),(24,8661844750610450),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(17323689501220900,AlphaNonzeroCrossRowTable.r9.form),(73625680380188825,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(34647379002441800,AlphaNonzeroCrossRowTable.r19.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(8661844750610450,AlphaNonzeroCrossRowTable.r24.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active65 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b0w b0wq 321492774677472629541 x hx h (by decide)
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(10,38978301377747025),(11,86618447506104500),(12,21654611876526125),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(20,8661844750610450),(21,8661844750610450),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(38978301377747025,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(21654611876526125,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(8661844750610450,AlphaNonzeroCrossRowTable.r20.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,8661844750610450),(10,38978301377747025),(11,86618447506104500),(12,17323689501220900),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(20,8661844750610450),(22,4330922375305225),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(38978301377747025,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(17323689501220900,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(8661844750610450,AlphaNonzeroCrossRowTable.r20.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(8,8661844750610450),(10,4330922375305225),(11,86618447506104500),(12,21654611876526125),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(21,8661844750610450),(23,34647379002441800),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r8.form),(4330922375305225,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(21654611876526125,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(34647379002441800,AlphaNonzeroCrossRowTable.r23.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active68 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(8,8661844750610450),(9,8661844750610450),(10,4330922375305225),(11,86618447506104500),(12,17323689501220900),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(22,4330922375305225),(23,34647379002441800),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r8.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(4330922375305225,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(17323689501220900,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(34647379002441800,AlphaNonzeroCrossRowTable.r23.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active69 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,8661844750610450),(10,21654611876526125),(11,86618447506104500),(12,21654611876526125),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(21,8661844750610450),(24,8661844750610450),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(8661844750610450,AlphaNonzeroCrossRowTable.r9.form),(21654611876526125,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(21654611876526125,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(8661844750610450,AlphaNonzeroCrossRowTable.r21.form),(8661844750610450,AlphaNonzeroCrossRowTable.r24.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active70 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b0w : Weights := [(0,349508431579831042),(1,27446995143360202),(2,72266216882894920),(3,491542758720),(5,-233869808266482150),(6,294502721520755300),(9,17323689501220900),(10,21654611876526125),(11,86618447506104500),(12,17323689501220900),(13,-8661844750610450),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(17,17323689501220900),(22,4330922375305225),(24,8661844750610450),(25,34647379002441800),(30,27)]
private def b0wq : List (ℤ × Form) := [(349508431579831042,AlphaNonzeroCrossRowTable.r0.form),(27446995143360202,AlphaNonzeroCrossRowTable.r1.form),(72266216882894920,AlphaNonzeroCrossRowTable.r2.form),(491542758720,AlphaNonzeroCrossRowTable.r3.form),(-233869808266482150,AlphaNonzeroCrossRowTable.r5.form),(294502721520755300,AlphaNonzeroCrossRowTable.r6.form),(17323689501220900,AlphaNonzeroCrossRowTable.r9.form),(21654611876526125,AlphaNonzeroCrossRowTable.r10.form),(86618447506104500,AlphaNonzeroCrossRowTable.r11.form),(17323689501220900,AlphaNonzeroCrossRowTable.r12.form),(-8661844750610450,AlphaNonzeroCrossRowTable.r13.form),(34647379002441800,AlphaNonzeroCrossRowTable.r14.form),(8661844750610450,AlphaNonzeroCrossRowTable.r15.form),(8661844750610450,AlphaNonzeroCrossRowTable.r16.form),(17323689501220900,AlphaNonzeroCrossRowTable.r17.form),(4330922375305225,AlphaNonzeroCrossRowTable.r22.form),(8661844750610450,AlphaNonzeroCrossRowTable.r24.form),(34647379002441800,AlphaNonzeroCrossRowTable.r25.form),(27,AlphaNonzeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active71 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b0w b0wq 321475450987971408641 x hx h (by decide)
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).2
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate26 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaNonzeroCross.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaNonzeroCross.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaNonzeroCross.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaNonzeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
