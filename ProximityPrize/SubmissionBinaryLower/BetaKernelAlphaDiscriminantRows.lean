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
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 4 z z) z)) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .le⟩
def r17 : Row := ⟨(n 1048576 (n 0 (n (-6) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-2) z z) (n (-2) z z)))), .le⟩
def r18 : Row := ⟨(n 5242880 (n 0 (n (-23) (n 0 (n (-1) z z) z) (n (-5) (n (-2) z z) z)) (n 0 (n 0 (n (-4) z z) z) (n 5 z z))) (n 0 z (n 20 (n (-5) z z) z))), .le⟩
def r19 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r27 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r28 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r29 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r30 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(10,160),(11,160),(14,64),(15,16),(16,16),(18,32),(19,3),(20,160)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(160,AlphaDiscriminantRowTable.r10.form),(160,AlphaDiscriminantRowTable.r11.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(160,AlphaDiscriminantRowTable.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 522439653 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(10,160),(11,160),(14,64),(15,16),(16,16),(18,32),(19,3),(20,160)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(160,AlphaDiscriminantRowTable.r10.form),(160,AlphaDiscriminantRowTable.r11.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(160,AlphaDiscriminantRowTable.r20.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 522439653 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(10,160),(11,160),(14,64),(15,16),(16,16),(18,32),(19,3),(20,160)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(160,AlphaDiscriminantRowTable.r10.form),(160,AlphaDiscriminantRowTable.r11.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(160,AlphaDiscriminantRowTable.r20.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 522439653 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(10,160),(11,160),(14,64),(15,16),(16,16),(18,32),(19,3),(20,160)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(160,AlphaDiscriminantRowTable.r10.form),(160,AlphaDiscriminantRowTable.r11.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(160,AlphaDiscriminantRowTable.r20.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 522439653 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(11,200),(12,40),(14,64),(15,16),(16,16),(18,32),(19,3),(21,40),(25,120)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(200,AlphaDiscriminantRowTable.r11.form),(40,AlphaDiscriminantRowTable.r12.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(40,AlphaDiscriminantRowTable.r21.form),(120,AlphaDiscriminantRowTable.r25.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 522439573 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,7900),(4,480),(6,-480),(7,608),(8,64),(9,64),(11,200),(12,40),(14,64),(15,16),(16,16),(18,32),(19,3),(21,40),(25,120)]
private def b0wq : List (ℤ × Form) := [(7900,AlphaDiscriminantRowTable.r2.form),(480,AlphaDiscriminantRowTable.r4.form),(-480,AlphaDiscriminantRowTable.r6.form),(608,AlphaDiscriminantRowTable.r7.form),(64,AlphaDiscriminantRowTable.r8.form),(64,AlphaDiscriminantRowTable.r9.form),(200,AlphaDiscriminantRowTable.r11.form),(40,AlphaDiscriminantRowTable.r12.form),(64,AlphaDiscriminantRowTable.r14.form),(16,AlphaDiscriminantRowTable.r15.form),(16,AlphaDiscriminantRowTable.r16.form),(32,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(40,AlphaDiscriminantRowTable.r21.form),(120,AlphaDiscriminantRowTable.r25.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 522439573 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,128180),(4,7840),(6,-7840),(7,9920),(8,960),(11,2720),(12,1280),(13,-960),(15,240),(16,240),(17,160),(18,480),(19,49),(22,960),(24,400),(25,2000)]
private def b0wq : List (ℤ × Form) := [(128180,AlphaDiscriminantRowTable.r2.form),(7840,AlphaDiscriminantRowTable.r4.form),(-7840,AlphaDiscriminantRowTable.r6.form),(9920,AlphaDiscriminantRowTable.r7.form),(960,AlphaDiscriminantRowTable.r8.form),(2720,AlphaDiscriminantRowTable.r11.form),(1280,AlphaDiscriminantRowTable.r12.form),(-960,AlphaDiscriminantRowTable.r13.form),(240,AlphaDiscriminantRowTable.r15.form),(240,AlphaDiscriminantRowTable.r16.form),(160,AlphaDiscriminantRowTable.r17.form),(480,AlphaDiscriminantRowTable.r18.form),(49,AlphaDiscriminantRowTable.r19.form),(960,AlphaDiscriminantRowTable.r22.form),(400,AlphaDiscriminantRowTable.r24.form),(2000,AlphaDiscriminantRowTable.r25.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 8481882471 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,128180),(4,7840),(6,-7840),(7,9920),(8,960),(9,960),(11,2720),(12,800),(13,-960),(15,240),(16,240),(17,160),(18,480),(19,49),(23,480),(24,400),(25,2000)]
private def b0wq : List (ℤ × Form) := [(128180,AlphaDiscriminantRowTable.r2.form),(7840,AlphaDiscriminantRowTable.r4.form),(-7840,AlphaDiscriminantRowTable.r6.form),(9920,AlphaDiscriminantRowTable.r7.form),(960,AlphaDiscriminantRowTable.r8.form),(960,AlphaDiscriminantRowTable.r9.form),(2720,AlphaDiscriminantRowTable.r11.form),(800,AlphaDiscriminantRowTable.r12.form),(-960,AlphaDiscriminantRowTable.r13.form),(240,AlphaDiscriminantRowTable.r15.form),(240,AlphaDiscriminantRowTable.r16.form),(160,AlphaDiscriminantRowTable.r17.form),(480,AlphaDiscriminantRowTable.r18.form),(49,AlphaDiscriminantRowTable.r19.form),(480,AlphaDiscriminantRowTable.r23.form),(400,AlphaDiscriminantRowTable.r24.form),(2000,AlphaDiscriminantRowTable.r25.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 8481882471 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,39460),(4,2400),(5,15),(6,-2400),(7,3017),(8,316),(9,316),(10,790),(11,790),(14,316),(15,79),(16,79),(18,158),(20,790),(26,15)]
private def b0wq : List (ℤ × Form) := [(39460,AlphaDiscriminantRowTable.r2.form),(2400,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-2400,AlphaDiscriminantRowTable.r6.form),(3017,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(316,AlphaDiscriminantRowTable.r9.form),(790,AlphaDiscriminantRowTable.r10.form),(790,AlphaDiscriminantRowTable.r11.form),(316,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r18.form),(790,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 2611689219 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,39460),(4,2400),(5,15),(6,-2400),(7,3017),(8,316),(9,316),(10,790),(11,790),(14,316),(15,79),(16,79),(18,158),(20,790),(26,15)]
private def b0wq : List (ℤ × Form) := [(39460,AlphaDiscriminantRowTable.r2.form),(2400,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-2400,AlphaDiscriminantRowTable.r6.form),(3017,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(316,AlphaDiscriminantRowTable.r9.form),(790,AlphaDiscriminantRowTable.r10.form),(790,AlphaDiscriminantRowTable.r11.form),(316,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r18.form),(790,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 2611689219 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,39460),(4,2400),(5,15),(6,-2400),(7,3017),(8,316),(9,316),(10,790),(11,790),(14,316),(15,79),(16,79),(18,158),(20,790),(26,15)]
private def b0wq : List (ℤ × Form) := [(39460,AlphaDiscriminantRowTable.r2.form),(2400,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-2400,AlphaDiscriminantRowTable.r6.form),(3017,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(316,AlphaDiscriminantRowTable.r9.form),(790,AlphaDiscriminantRowTable.r10.form),(790,AlphaDiscriminantRowTable.r11.form),(316,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r18.form),(790,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 2611689219 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,39460),(4,2400),(5,15),(6,-2400),(7,3017),(8,316),(9,316),(10,790),(11,790),(14,316),(15,79),(16,79),(18,158),(20,790),(26,15)]
private def b0wq : List (ℤ × Form) := [(39460,AlphaDiscriminantRowTable.r2.form),(2400,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-2400,AlphaDiscriminantRowTable.r6.form),(3017,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(316,AlphaDiscriminantRowTable.r9.form),(790,AlphaDiscriminantRowTable.r10.form),(790,AlphaDiscriminantRowTable.r11.form),(316,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r18.form),(790,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 2611689219 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,78920),(4,4800),(5,30),(6,-4800),(7,6034),(8,632),(9,632),(11,1975),(12,395),(14,632),(15,158),(16,158),(18,316),(21,395),(25,1185),(26,30)]
private def b0wq : List (ℤ × Form) := [(78920,AlphaDiscriminantRowTable.r2.form),(4800,AlphaDiscriminantRowTable.r4.form),(30,AlphaDiscriminantRowTable.r5.form),(-4800,AlphaDiscriminantRowTable.r6.form),(6034,AlphaDiscriminantRowTable.r7.form),(632,AlphaDiscriminantRowTable.r8.form),(632,AlphaDiscriminantRowTable.r9.form),(1975,AlphaDiscriminantRowTable.r11.form),(395,AlphaDiscriminantRowTable.r12.form),(632,AlphaDiscriminantRowTable.r14.form),(158,AlphaDiscriminantRowTable.r15.form),(158,AlphaDiscriminantRowTable.r16.form),(316,AlphaDiscriminantRowTable.r18.form),(395,AlphaDiscriminantRowTable.r21.form),(1185,AlphaDiscriminantRowTable.r25.form),(30,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 5223377648 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,78920),(4,4800),(5,30),(6,-4800),(7,6034),(8,632),(9,632),(11,1975),(12,395),(14,632),(15,158),(16,158),(18,316),(21,395),(25,1185),(26,30)]
private def b0wq : List (ℤ × Form) := [(78920,AlphaDiscriminantRowTable.r2.form),(4800,AlphaDiscriminantRowTable.r4.form),(30,AlphaDiscriminantRowTable.r5.form),(-4800,AlphaDiscriminantRowTable.r6.form),(6034,AlphaDiscriminantRowTable.r7.form),(632,AlphaDiscriminantRowTable.r8.form),(632,AlphaDiscriminantRowTable.r9.form),(1975,AlphaDiscriminantRowTable.r11.form),(395,AlphaDiscriminantRowTable.r12.form),(632,AlphaDiscriminantRowTable.r14.form),(158,AlphaDiscriminantRowTable.r15.form),(158,AlphaDiscriminantRowTable.r16.form),(316,AlphaDiscriminantRowTable.r18.form),(395,AlphaDiscriminantRowTable.r21.form),(1185,AlphaDiscriminantRowTable.r25.form),(30,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 5223377648 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,49140),(4,3040),(5,19),(6,-3040),(7,3811),(8,316),(9,158),(11,1106),(12,474),(13,-158),(14,158),(15,79),(16,79),(17,158),(18,158),(22,158),(25,790),(26,19)]
private def b0wq : List (ℤ × Form) := [(49140,AlphaDiscriminantRowTable.r2.form),(3040,AlphaDiscriminantRowTable.r4.form),(19,AlphaDiscriminantRowTable.r5.form),(-3040,AlphaDiscriminantRowTable.r6.form),(3811,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(158,AlphaDiscriminantRowTable.r9.form),(1106,AlphaDiscriminantRowTable.r11.form),(474,AlphaDiscriminantRowTable.r12.form),(-158,AlphaDiscriminantRowTable.r13.form),(158,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r17.form),(158,AlphaDiscriminantRowTable.r18.form),(158,AlphaDiscriminantRowTable.r22.form),(790,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 3257483171 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,49140),(4,3040),(5,19),(6,-3040),(7,3811),(8,316),(9,316),(11,1106),(12,395),(13,-158),(14,158),(15,79),(16,79),(17,158),(18,158),(23,79),(25,790),(26,19)]
private def b0wq : List (ℤ × Form) := [(49140,AlphaDiscriminantRowTable.r2.form),(3040,AlphaDiscriminantRowTable.r4.form),(19,AlphaDiscriminantRowTable.r5.form),(-3040,AlphaDiscriminantRowTable.r6.form),(3811,AlphaDiscriminantRowTable.r7.form),(316,AlphaDiscriminantRowTable.r8.form),(316,AlphaDiscriminantRowTable.r9.form),(1106,AlphaDiscriminantRowTable.r11.form),(395,AlphaDiscriminantRowTable.r12.form),(-158,AlphaDiscriminantRowTable.r13.form),(158,AlphaDiscriminantRowTable.r14.form),(79,AlphaDiscriminantRowTable.r15.form),(79,AlphaDiscriminantRowTable.r16.form),(158,AlphaDiscriminantRowTable.r17.form),(158,AlphaDiscriminantRowTable.r18.form),(79,AlphaDiscriminantRowTable.r23.form),(790,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r26.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 3257483171 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,126985231598523650),(1,13667307276478490),(2,14516159742994026),(3,89460066640),(5,-82287533483020922),(6,99611224742604274),(8,8661845629791676),(9,8661845629791676),(10,21654614074479190),(11,21654614074479190),(14,8661845629791676),(15,2165461407447919),(16,2165461407447919),(18,4330922814895838),(20,21654614074479190),(27,19)]
private def b0wq : List (ℤ × Form) := [(126985231598523650,AlphaDiscriminantRowTable.r0.form),(13667307276478490,AlphaDiscriminantRowTable.r1.form),(14516159742994026,AlphaDiscriminantRowTable.r2.form),(89460066640,AlphaDiscriminantRowTable.r3.form),(-82287533483020922,AlphaDiscriminantRowTable.r5.form),(99611224742604274,AlphaDiscriminantRowTable.r6.form),(8661845629791676,AlphaDiscriminantRowTable.r8.form),(8661845629791676,AlphaDiscriminantRowTable.r9.form),(21654614074479190,AlphaDiscriminantRowTable.r10.form),(21654614074479190,AlphaDiscriminantRowTable.r11.form),(8661845629791676,AlphaDiscriminantRowTable.r14.form),(2165461407447919,AlphaDiscriminantRowTable.r15.form),(2165461407447919,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r18.form),(21654614074479190,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 448904828999675491537 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,126985231598523650),(1,13667307276478490),(2,14516159742994026),(3,89460066640),(5,-82287533483020922),(6,99611224742604274),(8,8661845629791676),(9,8661845629791676),(10,21654614074479190),(11,21654614074479190),(14,8661845629791676),(15,2165461407447919),(16,2165461407447919),(18,4330922814895838),(20,21654614074479190),(27,19)]
private def b0wq : List (ℤ × Form) := [(126985231598523650,AlphaDiscriminantRowTable.r0.form),(13667307276478490,AlphaDiscriminantRowTable.r1.form),(14516159742994026,AlphaDiscriminantRowTable.r2.form),(89460066640,AlphaDiscriminantRowTable.r3.form),(-82287533483020922,AlphaDiscriminantRowTable.r5.form),(99611224742604274,AlphaDiscriminantRowTable.r6.form),(8661845629791676,AlphaDiscriminantRowTable.r8.form),(8661845629791676,AlphaDiscriminantRowTable.r9.form),(21654614074479190,AlphaDiscriminantRowTable.r10.form),(21654614074479190,AlphaDiscriminantRowTable.r11.form),(8661845629791676,AlphaDiscriminantRowTable.r14.form),(2165461407447919,AlphaDiscriminantRowTable.r15.form),(2165461407447919,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r18.form),(21654614074479190,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 448904828999675491537 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,126985231598523650),(1,13667307276478490),(2,14516159742994026),(3,89460066640),(5,-82287533483020922),(6,99611224742604274),(8,8661845629791676),(9,8661845629791676),(10,21654614074479190),(11,21654614074479190),(14,8661845629791676),(15,2165461407447919),(16,2165461407447919),(18,4330922814895838),(20,21654614074479190),(27,19)]
private def b0wq : List (ℤ × Form) := [(126985231598523650,AlphaDiscriminantRowTable.r0.form),(13667307276478490,AlphaDiscriminantRowTable.r1.form),(14516159742994026,AlphaDiscriminantRowTable.r2.form),(89460066640,AlphaDiscriminantRowTable.r3.form),(-82287533483020922,AlphaDiscriminantRowTable.r5.form),(99611224742604274,AlphaDiscriminantRowTable.r6.form),(8661845629791676,AlphaDiscriminantRowTable.r8.form),(8661845629791676,AlphaDiscriminantRowTable.r9.form),(21654614074479190,AlphaDiscriminantRowTable.r10.form),(21654614074479190,AlphaDiscriminantRowTable.r11.form),(8661845629791676,AlphaDiscriminantRowTable.r14.form),(2165461407447919,AlphaDiscriminantRowTable.r15.form),(2165461407447919,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r18.form),(21654614074479190,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 448904828999675491537 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,126985231598523650),(1,13667307276478490),(2,14516159742994026),(3,89460066640),(5,-82287533483020922),(6,99611224742604274),(8,8661845629791676),(9,8661845629791676),(10,21654614074479190),(11,21654614074479190),(14,8661845629791676),(15,2165461407447919),(16,2165461407447919),(18,4330922814895838),(20,21654614074479190),(27,19)]
private def b0wq : List (ℤ × Form) := [(126985231598523650,AlphaDiscriminantRowTable.r0.form),(13667307276478490,AlphaDiscriminantRowTable.r1.form),(14516159742994026,AlphaDiscriminantRowTable.r2.form),(89460066640,AlphaDiscriminantRowTable.r3.form),(-82287533483020922,AlphaDiscriminantRowTable.r5.form),(99611224742604274,AlphaDiscriminantRowTable.r6.form),(8661845629791676,AlphaDiscriminantRowTable.r8.form),(8661845629791676,AlphaDiscriminantRowTable.r9.form),(21654614074479190,AlphaDiscriminantRowTable.r10.form),(21654614074479190,AlphaDiscriminantRowTable.r11.form),(8661845629791676,AlphaDiscriminantRowTable.r14.form),(2165461407447919,AlphaDiscriminantRowTable.r15.form),(2165461407447919,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r18.form),(21654614074479190,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 448904828999675491537 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,253970463197047300),(1,27334614552956980),(2,29032319485988052),(3,178920133280),(5,-164575066966041844),(6,199222449485208548),(8,17323691259583352),(9,17323691259583352),(11,54136535186197975),(12,10827307037239595),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(18,8661845629791676),(21,10827307037239595),(25,32481921111718785),(27,38)]
private def b0wq : List (ℤ × Form) := [(253970463197047300,AlphaDiscriminantRowTable.r0.form),(27334614552956980,AlphaDiscriminantRowTable.r1.form),(29032319485988052,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066966041844,AlphaDiscriminantRowTable.r5.form),(199222449485208548,AlphaDiscriminantRowTable.r6.form),(17323691259583352,AlphaDiscriminantRowTable.r8.form),(17323691259583352,AlphaDiscriminantRowTable.r9.form),(54136535186197975,AlphaDiscriminantRowTable.r11.form),(10827307037239595,AlphaDiscriminantRowTable.r12.form),(17323691259583352,AlphaDiscriminantRowTable.r14.form),(4330922814895838,AlphaDiscriminantRowTable.r15.form),(4330922814895838,AlphaDiscriminantRowTable.r16.form),(8661845629791676,AlphaDiscriminantRowTable.r18.form),(10827307037239595,AlphaDiscriminantRowTable.r21.form),(32481921111718785,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 897788003385276503884 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,253970463197047300),(1,27334614552956980),(2,29032319485988052),(3,178920133280),(5,-164575066966041844),(6,199222449485208548),(8,17323691259583352),(9,17323691259583352),(11,54136535186197975),(12,10827307037239595),(14,17323691259583352),(15,4330922814895838),(16,4330922814895838),(18,8661845629791676),(21,10827307037239595),(25,32481921111718785),(27,38)]
private def b0wq : List (ℤ × Form) := [(253970463197047300,AlphaDiscriminantRowTable.r0.form),(27334614552956980,AlphaDiscriminantRowTable.r1.form),(29032319485988052,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066966041844,AlphaDiscriminantRowTable.r5.form),(199222449485208548,AlphaDiscriminantRowTable.r6.form),(17323691259583352,AlphaDiscriminantRowTable.r8.form),(17323691259583352,AlphaDiscriminantRowTable.r9.form),(54136535186197975,AlphaDiscriminantRowTable.r11.form),(10827307037239595,AlphaDiscriminantRowTable.r12.form),(17323691259583352,AlphaDiscriminantRowTable.r14.form),(4330922814895838,AlphaDiscriminantRowTable.r15.form),(4330922814895838,AlphaDiscriminantRowTable.r16.form),(8661845629791676,AlphaDiscriminantRowTable.r18.form),(10827307037239595,AlphaDiscriminantRowTable.r21.form),(32481921111718785,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 897788003385276503884 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,414600804311755902),(1,44826524945082222),(2,24574190661897148),(3,291922322720),(5,-268517214523541956),(6,324819211117187850),(8,25985536889375028),(11,73625687853229246),(12,34647382519166704),(13,-25985536889375028),(15,6496384222343757),(16,6496384222343757),(17,4330922814895838),(18,12992768444687514),(22,25985536889375028),(24,10827307037239595),(25,54136535186197975),(27,62)]
private def b0wq : List (ℤ × Form) := [(414600804311755902,AlphaDiscriminantRowTable.r0.form),(44826524945082222,AlphaDiscriminantRowTable.r1.form),(24574190661897148,AlphaDiscriminantRowTable.r2.form),(291922322720,AlphaDiscriminantRowTable.r3.form),(-268517214523541956,AlphaDiscriminantRowTable.r5.form),(324819211117187850,AlphaDiscriminantRowTable.r6.form),(25985536889375028,AlphaDiscriminantRowTable.r8.form),(73625687853229246,AlphaDiscriminantRowTable.r11.form),(34647382519166704,AlphaDiscriminantRowTable.r12.form),(-25985536889375028,AlphaDiscriminantRowTable.r13.form),(6496384222343757,AlphaDiscriminantRowTable.r15.form),(6496384222343757,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r17.form),(12992768444687514,AlphaDiscriminantRowTable.r18.form),(25985536889375028,AlphaDiscriminantRowTable.r22.form),(10827307037239595,AlphaDiscriminantRowTable.r24.form),(54136535186197975,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 30715015458376344289 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,414600804311755902),(1,44826524945082222),(2,24574190661897148),(3,291922322720),(5,-268517214523541956),(6,324819211117187850),(8,25985536889375028),(9,25985536889375028),(11,73625687853229246),(12,21654614074479190),(13,-25985536889375028),(15,6496384222343757),(16,6496384222343757),(17,4330922814895838),(18,12992768444687514),(23,12992768444687514),(24,10827307037239595),(25,54136535186197975),(27,62)]
private def b0wq : List (ℤ × Form) := [(414600804311755902,AlphaDiscriminantRowTable.r0.form),(44826524945082222,AlphaDiscriminantRowTable.r1.form),(24574190661897148,AlphaDiscriminantRowTable.r2.form),(291922322720,AlphaDiscriminantRowTable.r3.form),(-268517214523541956,AlphaDiscriminantRowTable.r5.form),(324819211117187850,AlphaDiscriminantRowTable.r6.form),(25985536889375028,AlphaDiscriminantRowTable.r8.form),(25985536889375028,AlphaDiscriminantRowTable.r9.form),(73625687853229246,AlphaDiscriminantRowTable.r11.form),(21654614074479190,AlphaDiscriminantRowTable.r12.form),(-25985536889375028,AlphaDiscriminantRowTable.r13.form),(6496384222343757,AlphaDiscriminantRowTable.r15.form),(6496384222343757,AlphaDiscriminantRowTable.r16.form),(4330922814895838,AlphaDiscriminantRowTable.r17.form),(12992768444687514,AlphaDiscriminantRowTable.r18.form),(12992768444687514,AlphaDiscriminantRowTable.r23.form),(10827307037239595,AlphaDiscriminantRowTable.r24.form),(54136535186197975,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 30715015458376344289 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(10,21654611887353480),(11,21654611887353480),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(20,21654611887353480),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(21654611887353480,AlphaDiscriminantRowTable.r10.form),(21654611887353480,AlphaDiscriminantRowTable.r11.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(21654611887353480,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 449503456523843922078 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(10,21654611887353480),(11,21654611887353480),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(20,21654611887353480),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(21654611887353480,AlphaDiscriminantRowTable.r10.form),(21654611887353480,AlphaDiscriminantRowTable.r11.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(21654611887353480,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 449503456523843922078 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(10,21654611887353480),(11,21654611887353480),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(20,21654611887353480),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(21654611887353480,AlphaDiscriminantRowTable.r10.form),(21654611887353480,AlphaDiscriminantRowTable.r11.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(21654611887353480,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 449503456523843922078 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(10,21654611887353480),(11,21654611887353480),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(20,21654611887353480),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(21654611887353480,AlphaDiscriminantRowTable.r10.form),(21654611887353480,AlphaDiscriminantRowTable.r11.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(21654611887353480,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 449503456523843922078 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(11,27068264859191850),(12,5413652971838370),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(21,5413652971838370),(25,16240958915515110),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(27068264859191850,AlphaDiscriminantRowTable.r11.form),(5413652971838370,AlphaDiscriminantRowTable.r12.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(5413652971838370,AlphaDiscriminantRowTable.r21.form),(16240958915515110,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 449492629217900245338 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,126985302263160318),(1,13667389386261438),(2,14519494039359932),(3,172950229920),(5,-82287525171943224),(6,99611214681826008),(8,8661844754941392),(9,8661844754941392),(11,27068264859191850),(12,5413652971838370),(14,8661844754941392),(15,2165461188735348),(16,2165461188735348),(18,4330922377470696),(21,5413652971838370),(25,16240958915515110),(28,19)]
private def b0wq : List (ℤ × Form) := [(126985302263160318,AlphaDiscriminantRowTable.r0.form),(13667389386261438,AlphaDiscriminantRowTable.r1.form),(14519494039359932,AlphaDiscriminantRowTable.r2.form),(172950229920,AlphaDiscriminantRowTable.r3.form),(-82287525171943224,AlphaDiscriminantRowTable.r5.form),(99611214681826008,AlphaDiscriminantRowTable.r6.form),(8661844754941392,AlphaDiscriminantRowTable.r8.form),(8661844754941392,AlphaDiscriminantRowTable.r9.form),(27068264859191850,AlphaDiscriminantRowTable.r11.form),(5413652971838370,AlphaDiscriminantRowTable.r12.form),(8661844754941392,AlphaDiscriminantRowTable.r14.form),(2165461188735348,AlphaDiscriminantRowTable.r15.form),(2165461188735348,AlphaDiscriminantRowTable.r16.form),(4330922377470696,AlphaDiscriminantRowTable.r18.form),(5413652971838370,AlphaDiscriminantRowTable.r21.form),(16240958915515110,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 449492629217900245338 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,207300517439300274),(1,22413396429623154),(2,12292536649822268),(3,282181954080),(5,-134258593701591576),(6,162409589155151100),(8,12992767132412088),(11,36812840208500916),(12,17323689509882784),(13,-12992767132412088),(15,3248191783103022),(16,3248191783103022),(17,2165461188735348),(18,6496383566206044),(22,12992767132412088),(24,5413652971838370),(25,27068264859191850),(28,31)]
private def b0wq : List (ℤ × Form) := [(207300517439300274,AlphaDiscriminantRowTable.r0.form),(22413396429623154,AlphaDiscriminantRowTable.r1.form),(12292536649822268,AlphaDiscriminantRowTable.r2.form),(282181954080,AlphaDiscriminantRowTable.r3.form),(-134258593701591576,AlphaDiscriminantRowTable.r5.form),(162409589155151100,AlphaDiscriminantRowTable.r6.form),(12992767132412088,AlphaDiscriminantRowTable.r8.form),(36812840208500916,AlphaDiscriminantRowTable.r11.form),(17323689509882784,AlphaDiscriminantRowTable.r12.form),(-12992767132412088,AlphaDiscriminantRowTable.r13.form),(3248191783103022,AlphaDiscriminantRowTable.r15.form),(3248191783103022,AlphaDiscriminantRowTable.r16.form),(2165461188735348,AlphaDiscriminantRowTable.r17.form),(6496383566206044,AlphaDiscriminantRowTable.r18.form),(12992767132412088,AlphaDiscriminantRowTable.r22.form),(5413652971838370,AlphaDiscriminantRowTable.r24.form),(27068264859191850,AlphaDiscriminantRowTable.r25.form),(31,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 16334288218939710720 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,207300517439300274),(1,22413396429623154),(2,12292536649822268),(3,282181954080),(5,-134258593701591576),(6,162409589155151100),(8,12992767132412088),(9,12992767132412088),(11,36812840208500916),(12,10827305943676740),(13,-12992767132412088),(15,3248191783103022),(16,3248191783103022),(17,2165461188735348),(18,6496383566206044),(23,6496383566206044),(24,5413652971838370),(25,27068264859191850),(28,31)]
private def b0wq : List (ℤ × Form) := [(207300517439300274,AlphaDiscriminantRowTable.r0.form),(22413396429623154,AlphaDiscriminantRowTable.r1.form),(12292536649822268,AlphaDiscriminantRowTable.r2.form),(282181954080,AlphaDiscriminantRowTable.r3.form),(-134258593701591576,AlphaDiscriminantRowTable.r5.form),(162409589155151100,AlphaDiscriminantRowTable.r6.form),(12992767132412088,AlphaDiscriminantRowTable.r8.form),(12992767132412088,AlphaDiscriminantRowTable.r9.form),(36812840208500916,AlphaDiscriminantRowTable.r11.form),(10827305943676740,AlphaDiscriminantRowTable.r12.form),(-12992767132412088,AlphaDiscriminantRowTable.r13.form),(3248191783103022,AlphaDiscriminantRowTable.r15.form),(3248191783103022,AlphaDiscriminantRowTable.r16.form),(2165461188735348,AlphaDiscriminantRowTable.r17.form),(6496383566206044,AlphaDiscriminantRowTable.r18.form),(6496383566206044,AlphaDiscriminantRowTable.r23.form),(5413652971838370,AlphaDiscriminantRowTable.r24.form),(27068264859191850,AlphaDiscriminantRowTable.r25.form),(31,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 16334288218939710720 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,253970463070061888),(1,27334614539289848),(2,29032319471471628),(3,178920133280),(5,-164575066883753946),(6,199222449385596882),(8,17323691250921468),(9,17323691250921468),(10,43309228127303670),(11,43309228127303670),(14,17323691250921468),(15,4330922812730367),(16,4330922812730367),(18,8661845625460734),(20,43309228127303670),(29,19)]
private def b0wq : List (ℤ × Form) := [(253970463070061888,AlphaDiscriminantRowTable.r0.form),(27334614539289848,AlphaDiscriminantRowTable.r1.form),(29032319471471628,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066883753946,AlphaDiscriminantRowTable.r5.form),(199222449385596882,AlphaDiscriminantRowTable.r6.form),(17323691250921468,AlphaDiscriminantRowTable.r8.form),(17323691250921468,AlphaDiscriminantRowTable.r9.form),(43309228127303670,AlphaDiscriminantRowTable.r10.form),(43309228127303670,AlphaDiscriminantRowTable.r11.form),(17323691250921468,AlphaDiscriminantRowTable.r14.form),(4330922812730367,AlphaDiscriminantRowTable.r15.form),(4330922812730367,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r18.form),(43309228127303670,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 897809657549261640395 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,253970463070061888),(1,27334614539289848),(2,29032319471471628),(3,178920133280),(5,-164575066883753946),(6,199222449385596882),(8,17323691250921468),(9,17323691250921468),(10,43309228127303670),(11,43309228127303670),(14,17323691250921468),(15,4330922812730367),(16,4330922812730367),(18,8661845625460734),(20,43309228127303670),(29,19)]
private def b0wq : List (ℤ × Form) := [(253970463070061888,AlphaDiscriminantRowTable.r0.form),(27334614539289848,AlphaDiscriminantRowTable.r1.form),(29032319471471628,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066883753946,AlphaDiscriminantRowTable.r5.form),(199222449385596882,AlphaDiscriminantRowTable.r6.form),(17323691250921468,AlphaDiscriminantRowTable.r8.form),(17323691250921468,AlphaDiscriminantRowTable.r9.form),(43309228127303670,AlphaDiscriminantRowTable.r10.form),(43309228127303670,AlphaDiscriminantRowTable.r11.form),(17323691250921468,AlphaDiscriminantRowTable.r14.form),(4330922812730367,AlphaDiscriminantRowTable.r15.form),(4330922812730367,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r18.form),(43309228127303670,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 897809657549261640395 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,253970463070061888),(1,27334614539289848),(2,29032319471471628),(3,178920133280),(5,-164575066883753946),(6,199222449385596882),(8,17323691250921468),(9,17323691250921468),(10,43309228127303670),(11,43309228127303670),(14,17323691250921468),(15,4330922812730367),(16,4330922812730367),(18,8661845625460734),(20,43309228127303670),(29,19)]
private def b0wq : List (ℤ × Form) := [(253970463070061888,AlphaDiscriminantRowTable.r0.form),(27334614539289848,AlphaDiscriminantRowTable.r1.form),(29032319471471628,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066883753946,AlphaDiscriminantRowTable.r5.form),(199222449385596882,AlphaDiscriminantRowTable.r6.form),(17323691250921468,AlphaDiscriminantRowTable.r8.form),(17323691250921468,AlphaDiscriminantRowTable.r9.form),(43309228127303670,AlphaDiscriminantRowTable.r10.form),(43309228127303670,AlphaDiscriminantRowTable.r11.form),(17323691250921468,AlphaDiscriminantRowTable.r14.form),(4330922812730367,AlphaDiscriminantRowTable.r15.form),(4330922812730367,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r18.form),(43309228127303670,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 897809657549261640395 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,253970463070061888),(1,27334614539289848),(2,29032319471471628),(3,178920133280),(5,-164575066883753946),(6,199222449385596882),(8,17323691250921468),(9,17323691250921468),(10,43309228127303670),(11,43309228127303670),(14,17323691250921468),(15,4330922812730367),(16,4330922812730367),(18,8661845625460734),(20,43309228127303670),(29,19)]
private def b0wq : List (ℤ × Form) := [(253970463070061888,AlphaDiscriminantRowTable.r0.form),(27334614539289848,AlphaDiscriminantRowTable.r1.form),(29032319471471628,AlphaDiscriminantRowTable.r2.form),(178920133280,AlphaDiscriminantRowTable.r3.form),(-164575066883753946,AlphaDiscriminantRowTable.r5.form),(199222449385596882,AlphaDiscriminantRowTable.r6.form),(17323691250921468,AlphaDiscriminantRowTable.r8.form),(17323691250921468,AlphaDiscriminantRowTable.r9.form),(43309228127303670,AlphaDiscriminantRowTable.r10.form),(43309228127303670,AlphaDiscriminantRowTable.r11.form),(17323691250921468,AlphaDiscriminantRowTable.r14.form),(4330922812730367,AlphaDiscriminantRowTable.r15.form),(4330922812730367,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r18.form),(43309228127303670,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 897809657549261640395 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,507940926140123776),(1,54669229078579696),(2,58064638942943256),(3,357840266560),(5,-329150133767507892),(6,398444898771193764),(8,34647382501842936),(9,34647382501842936),(11,108273070318259175),(12,21654614063651835),(14,34647382501842936),(15,8661845625460734),(16,8661845625460734),(18,17323691250921468),(21,21654614063651835),(25,64963842190955505),(29,38)]
private def b0wq : List (ℤ × Form) := [(507940926140123776,AlphaDiscriminantRowTable.r0.form),(54669229078579696,AlphaDiscriminantRowTable.r1.form),(58064638942943256,AlphaDiscriminantRowTable.r2.form),(357840266560,AlphaDiscriminantRowTable.r3.form),(-329150133767507892,AlphaDiscriminantRowTable.r5.form),(398444898771193764,AlphaDiscriminantRowTable.r6.form),(34647382501842936,AlphaDiscriminantRowTable.r8.form),(34647382501842936,AlphaDiscriminantRowTable.r9.form),(108273070318259175,AlphaDiscriminantRowTable.r11.form),(21654614063651835,AlphaDiscriminantRowTable.r12.form),(34647382501842936,AlphaDiscriminantRowTable.r14.form),(8661845625460734,AlphaDiscriminantRowTable.r15.form),(8661845625460734,AlphaDiscriminantRowTable.r16.form),(17323691250921468,AlphaDiscriminantRowTable.r18.form),(21654614063651835,AlphaDiscriminantRowTable.r21.form),(64963842190955505,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 1795576005870395977120 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,507940926140123776),(1,54669229078579696),(2,58064638942943256),(3,357840266560),(5,-329150133767507892),(6,398444898771193764),(8,34647382501842936),(9,34647382501842936),(11,108273070318259175),(12,21654614063651835),(14,34647382501842936),(15,8661845625460734),(16,8661845625460734),(18,17323691250921468),(21,21654614063651835),(25,64963842190955505),(29,38)]
private def b0wq : List (ℤ × Form) := [(507940926140123776,AlphaDiscriminantRowTable.r0.form),(54669229078579696,AlphaDiscriminantRowTable.r1.form),(58064638942943256,AlphaDiscriminantRowTable.r2.form),(357840266560,AlphaDiscriminantRowTable.r3.form),(-329150133767507892,AlphaDiscriminantRowTable.r5.form),(398444898771193764,AlphaDiscriminantRowTable.r6.form),(34647382501842936,AlphaDiscriminantRowTable.r8.form),(34647382501842936,AlphaDiscriminantRowTable.r9.form),(108273070318259175,AlphaDiscriminantRowTable.r11.form),(21654614063651835,AlphaDiscriminantRowTable.r12.form),(34647382501842936,AlphaDiscriminantRowTable.r14.form),(8661845625460734,AlphaDiscriminantRowTable.r15.form),(8661845625460734,AlphaDiscriminantRowTable.r16.form),(17323691250921468,AlphaDiscriminantRowTable.r18.form),(21654614063651835,AlphaDiscriminantRowTable.r21.form),(64963842190955505,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 1795576005870395977120 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,829201608208910410),(1,89653049845338490),(2,49148381299219344),(3,583844645440),(5,-537034428778565508),(6,649638421909555050),(8,51971073752764404),(11,147251375632832478),(12,69294765003685872),(13,-51971073752764404),(15,12992768438191101),(16,12992768438191101),(17,8661845625460734),(18,25985536876382202),(22,51971073752764404),(24,21654614063651835),(25,108273070318259175),(29,62)]
private def b0wq : List (ℤ × Form) := [(829201608208910410,AlphaDiscriminantRowTable.r0.form),(89653049845338490,AlphaDiscriminantRowTable.r1.form),(49148381299219344,AlphaDiscriminantRowTable.r2.form),(583844645440,AlphaDiscriminantRowTable.r3.form),(-537034428778565508,AlphaDiscriminantRowTable.r5.form),(649638421909555050,AlphaDiscriminantRowTable.r6.form),(51971073752764404,AlphaDiscriminantRowTable.r8.form),(147251375632832478,AlphaDiscriminantRowTable.r11.form),(69294765003685872,AlphaDiscriminantRowTable.r12.form),(-51971073752764404,AlphaDiscriminantRowTable.r13.form),(12992768438191101,AlphaDiscriminantRowTable.r15.form),(12992768438191101,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r17.form),(25985536876382202,AlphaDiscriminantRowTable.r18.form),(51971073752764404,AlphaDiscriminantRowTable.r22.form),(21654614063651835,AlphaDiscriminantRowTable.r24.form),(108273070318259175,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 61430030882178770869 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,829201608208910410),(1,89653049845338490),(2,49148381299219344),(3,583844645440),(5,-537034428778565508),(6,649638421909555050),(8,51971073752764404),(9,51971073752764404),(11,147251375632832478),(12,43309228127303670),(13,-51971073752764404),(15,12992768438191101),(16,12992768438191101),(17,8661845625460734),(18,25985536876382202),(23,25985536876382202),(24,21654614063651835),(25,108273070318259175),(29,62)]
private def b0wq : List (ℤ × Form) := [(829201608208910410,AlphaDiscriminantRowTable.r0.form),(89653049845338490,AlphaDiscriminantRowTable.r1.form),(49148381299219344,AlphaDiscriminantRowTable.r2.form),(583844645440,AlphaDiscriminantRowTable.r3.form),(-537034428778565508,AlphaDiscriminantRowTable.r5.form),(649638421909555050,AlphaDiscriminantRowTable.r6.form),(51971073752764404,AlphaDiscriminantRowTable.r8.form),(51971073752764404,AlphaDiscriminantRowTable.r9.form),(147251375632832478,AlphaDiscriminantRowTable.r11.form),(43309228127303670,AlphaDiscriminantRowTable.r12.form),(-51971073752764404,AlphaDiscriminantRowTable.r13.form),(12992768438191101,AlphaDiscriminantRowTable.r15.form),(12992768438191101,AlphaDiscriminantRowTable.r16.form),(8661845625460734,AlphaDiscriminantRowTable.r17.form),(25985536876382202,AlphaDiscriminantRowTable.r18.form),(25985536876382202,AlphaDiscriminantRowTable.r23.form),(21654614063651835,AlphaDiscriminantRowTable.r24.form),(108273070318259175,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r29.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 61430030882178770869 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,253970604399335224),(1,27334778758855744),(2,29038988064203440),(3,345900459840),(5,-164575050261598550),(6,199222429264040350),(8,17323689501220900),(9,17323689501220900),(10,43309223753052250),(11,43309223753052250),(14,17323689501220900),(15,4330922375305225),(16,4330922375305225),(18,8661844750610450),(20,43309223753052250),(30,19)]
private def b0wq : List (ℤ × Form) := [(253970604399335224,AlphaDiscriminantRowTable.r0.form),(27334778758855744,AlphaDiscriminantRowTable.r1.form),(29038988064203440,AlphaDiscriminantRowTable.r2.form),(345900459840,AlphaDiscriminantRowTable.r3.form),(-164575050261598550,AlphaDiscriminantRowTable.r5.form),(199222429264040350,AlphaDiscriminantRowTable.r6.form),(17323689501220900,AlphaDiscriminantRowTable.r8.form),(17323689501220900,AlphaDiscriminantRowTable.r9.form),(43309223753052250,AlphaDiscriminantRowTable.r10.form),(43309223753052250,AlphaDiscriminantRowTable.r11.form),(17323689501220900,AlphaDiscriminantRowTable.r14.form),(4330922375305225,AlphaDiscriminantRowTable.r15.form),(4330922375305225,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r18.form),(43309223753052250,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 899006912597598501477 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,253970604399335224),(1,27334778758855744),(2,29038988064203440),(3,345900459840),(5,-164575050261598550),(6,199222429264040350),(8,17323689501220900),(9,17323689501220900),(10,43309223753052250),(11,43309223753052250),(14,17323689501220900),(15,4330922375305225),(16,4330922375305225),(18,8661844750610450),(20,43309223753052250),(30,19)]
private def b0wq : List (ℤ × Form) := [(253970604399335224,AlphaDiscriminantRowTable.r0.form),(27334778758855744,AlphaDiscriminantRowTable.r1.form),(29038988064203440,AlphaDiscriminantRowTable.r2.form),(345900459840,AlphaDiscriminantRowTable.r3.form),(-164575050261598550,AlphaDiscriminantRowTable.r5.form),(199222429264040350,AlphaDiscriminantRowTable.r6.form),(17323689501220900,AlphaDiscriminantRowTable.r8.form),(17323689501220900,AlphaDiscriminantRowTable.r9.form),(43309223753052250,AlphaDiscriminantRowTable.r10.form),(43309223753052250,AlphaDiscriminantRowTable.r11.form),(17323689501220900,AlphaDiscriminantRowTable.r14.form),(4330922375305225,AlphaDiscriminantRowTable.r15.form),(4330922375305225,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r18.form),(43309223753052250,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 899006912597598501477 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,253970604399335224),(1,27334778758855744),(2,29038988064203440),(3,345900459840),(5,-164575050261598550),(6,199222429264040350),(8,17323689501220900),(9,17323689501220900),(10,43309223753052250),(11,43309223753052250),(14,17323689501220900),(15,4330922375305225),(16,4330922375305225),(18,8661844750610450),(20,43309223753052250),(30,19)]
private def b0wq : List (ℤ × Form) := [(253970604399335224,AlphaDiscriminantRowTable.r0.form),(27334778758855744,AlphaDiscriminantRowTable.r1.form),(29038988064203440,AlphaDiscriminantRowTable.r2.form),(345900459840,AlphaDiscriminantRowTable.r3.form),(-164575050261598550,AlphaDiscriminantRowTable.r5.form),(199222429264040350,AlphaDiscriminantRowTable.r6.form),(17323689501220900,AlphaDiscriminantRowTable.r8.form),(17323689501220900,AlphaDiscriminantRowTable.r9.form),(43309223753052250,AlphaDiscriminantRowTable.r10.form),(43309223753052250,AlphaDiscriminantRowTable.r11.form),(17323689501220900,AlphaDiscriminantRowTable.r14.form),(4330922375305225,AlphaDiscriminantRowTable.r15.form),(4330922375305225,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r18.form),(43309223753052250,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 899006912597598501477 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,253970604399335224),(1,27334778758855744),(2,29038988064203440),(3,345900459840),(5,-164575050261598550),(6,199222429264040350),(8,17323689501220900),(9,17323689501220900),(10,43309223753052250),(11,43309223753052250),(14,17323689501220900),(15,4330922375305225),(16,4330922375305225),(18,8661844750610450),(20,43309223753052250),(30,19)]
private def b0wq : List (ℤ × Form) := [(253970604399335224,AlphaDiscriminantRowTable.r0.form),(27334778758855744,AlphaDiscriminantRowTable.r1.form),(29038988064203440,AlphaDiscriminantRowTable.r2.form),(345900459840,AlphaDiscriminantRowTable.r3.form),(-164575050261598550,AlphaDiscriminantRowTable.r5.form),(199222429264040350,AlphaDiscriminantRowTable.r6.form),(17323689501220900,AlphaDiscriminantRowTable.r8.form),(17323689501220900,AlphaDiscriminantRowTable.r9.form),(43309223753052250,AlphaDiscriminantRowTable.r10.form),(43309223753052250,AlphaDiscriminantRowTable.r11.form),(17323689501220900,AlphaDiscriminantRowTable.r14.form),(4330922375305225,AlphaDiscriminantRowTable.r15.form),(4330922375305225,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r18.form),(43309223753052250,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 899006912597598501477 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,507941208798670448),(1,54669557517711488),(2,58077976128406880),(3,691800919680),(5,-329150100523197100),(6,398444858528080700),(8,34647379002441800),(9,34647379002441800),(11,108273059382630625),(12,21654611876526125),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(18,17323689501220900),(21,21654611876526125),(25,64963835629578375),(30,38)]
private def b0wq : List (ℤ × Form) := [(507941208798670448,AlphaDiscriminantRowTable.r0.form),(54669557517711488,AlphaDiscriminantRowTable.r1.form),(58077976128406880,AlphaDiscriminantRowTable.r2.form),(691800919680,AlphaDiscriminantRowTable.r3.form),(-329150100523197100,AlphaDiscriminantRowTable.r5.form),(398444858528080700,AlphaDiscriminantRowTable.r6.form),(34647379002441800,AlphaDiscriminantRowTable.r8.form),(34647379002441800,AlphaDiscriminantRowTable.r9.form),(108273059382630625,AlphaDiscriminantRowTable.r11.form),(21654611876526125,AlphaDiscriminantRowTable.r12.form),(34647379002441800,AlphaDiscriminantRowTable.r14.form),(8661844750610450,AlphaDiscriminantRowTable.r15.form),(8661844750610450,AlphaDiscriminantRowTable.r16.form),(17323689501220900,AlphaDiscriminantRowTable.r18.form),(21654611876526125,AlphaDiscriminantRowTable.r21.form),(64963835629578375,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 1797970515971443950704 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,507941208798670448),(1,54669557517711488),(2,58077976128406880),(3,691800919680),(5,-329150100523197100),(6,398444858528080700),(8,34647379002441800),(9,34647379002441800),(11,108273059382630625),(12,21654611876526125),(14,34647379002441800),(15,8661844750610450),(16,8661844750610450),(18,17323689501220900),(21,21654611876526125),(25,64963835629578375),(30,38)]
private def b0wq : List (ℤ × Form) := [(507941208798670448,AlphaDiscriminantRowTable.r0.form),(54669557517711488,AlphaDiscriminantRowTable.r1.form),(58077976128406880,AlphaDiscriminantRowTable.r2.form),(691800919680,AlphaDiscriminantRowTable.r3.form),(-329150100523197100,AlphaDiscriminantRowTable.r5.form),(398444858528080700,AlphaDiscriminantRowTable.r6.form),(34647379002441800,AlphaDiscriminantRowTable.r8.form),(34647379002441800,AlphaDiscriminantRowTable.r9.form),(108273059382630625,AlphaDiscriminantRowTable.r11.form),(21654611876526125,AlphaDiscriminantRowTable.r12.form),(34647379002441800,AlphaDiscriminantRowTable.r14.form),(8661844750610450,AlphaDiscriminantRowTable.r15.form),(8661844750610450,AlphaDiscriminantRowTable.r16.form),(17323689501220900,AlphaDiscriminantRowTable.r18.form),(21654611876526125,AlphaDiscriminantRowTable.r21.form),(64963835629578375,AlphaDiscriminantRowTable.r25.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 1797970515971443950704 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,829202069342599702),(1,89653585673666662),(2,49170146574714120),(3,1128727816320),(5,-537034374537847900),(6,649638356295783750),(8,51971068503662700),(11,147251360760377650),(12,69294758004883600),(13,-51971068503662700),(15,12992767125915675),(16,12992767125915675),(17,8661844750610450),(18,25985534251831350),(22,51971068503662700),(24,21654611876526125),(25,108273059382630625),(30,62)]
private def b0wq : List (ℤ × Form) := [(829202069342599702,AlphaDiscriminantRowTable.r0.form),(89653585673666662,AlphaDiscriminantRowTable.r1.form),(49170146574714120,AlphaDiscriminantRowTable.r2.form),(1128727816320,AlphaDiscriminantRowTable.r3.form),(-537034374537847900,AlphaDiscriminantRowTable.r5.form),(649638356295783750,AlphaDiscriminantRowTable.r6.form),(51971068503662700,AlphaDiscriminantRowTable.r8.form),(147251360760377650,AlphaDiscriminantRowTable.r11.form),(69294758004883600,AlphaDiscriminantRowTable.r12.form),(-51971068503662700,AlphaDiscriminantRowTable.r13.form),(12992767125915675,AlphaDiscriminantRowTable.r15.form),(12992767125915675,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r17.form),(25985534251831350,AlphaDiscriminantRowTable.r18.form),(51971068503662700,AlphaDiscriminantRowTable.r22.form),(21654611876526125,AlphaDiscriminantRowTable.r24.form),(108273059382630625,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 65337152841184925171 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,829202069342599702),(1,89653585673666662),(2,49170146574714120),(3,1128727816320),(5,-537034374537847900),(6,649638356295783750),(8,51971068503662700),(9,51971068503662700),(11,147251360760377650),(12,43309223753052250),(13,-51971068503662700),(15,12992767125915675),(16,12992767125915675),(17,8661844750610450),(18,25985534251831350),(23,25985534251831350),(24,21654611876526125),(25,108273059382630625),(30,62)]
private def b0wq : List (ℤ × Form) := [(829202069342599702,AlphaDiscriminantRowTable.r0.form),(89653585673666662,AlphaDiscriminantRowTable.r1.form),(49170146574714120,AlphaDiscriminantRowTable.r2.form),(1128727816320,AlphaDiscriminantRowTable.r3.form),(-537034374537847900,AlphaDiscriminantRowTable.r5.form),(649638356295783750,AlphaDiscriminantRowTable.r6.form),(51971068503662700,AlphaDiscriminantRowTable.r8.form),(51971068503662700,AlphaDiscriminantRowTable.r9.form),(147251360760377650,AlphaDiscriminantRowTable.r11.form),(43309223753052250,AlphaDiscriminantRowTable.r12.form),(-51971068503662700,AlphaDiscriminantRowTable.r13.form),(12992767125915675,AlphaDiscriminantRowTable.r15.form),(12992767125915675,AlphaDiscriminantRowTable.r16.form),(8661844750610450,AlphaDiscriminantRowTable.r17.form),(25985534251831350,AlphaDiscriminantRowTable.r18.form),(25985534251831350,AlphaDiscriminantRowTable.r23.form),(21654611876526125,AlphaDiscriminantRowTable.r24.form),(108273059382630625,AlphaDiscriminantRowTable.r25.form),(62,AlphaDiscriminantRowTable.r30.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 65337152841184925171 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate26 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminant.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminant.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminant.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminant.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
