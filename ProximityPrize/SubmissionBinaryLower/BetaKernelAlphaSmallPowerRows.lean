import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaSmallPower
section Merged_BetaKernelAlphaSmallPower
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaSmallPowerRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-36773) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433613) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r8 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r9 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r13 : Row := ⟨(n 1572864 (n 0 (n (-9) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-3) z z) (n (-3) z z)))), .le⟩
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 4194304 (n 0 (n (-20) (n 0 (n (-1) z z) z) (n (-4) (n (-2) z z) z)) (n 0 z (n 4 z z))) (n 0 z (n 16 (n (-4) z z) z))), .le⟩
def r16 : Row := ⟨(n 210927319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r17 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r18 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r22 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r23 : Row := ⟨(n 216170194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r24 : Row := ⟨(n (-23883137167532067343652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r25 : Row := ⟨(n (-23883103459339244295738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r26 : Row := ⟨(n (-47766274311180953965270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r27 : Row := ⟨(n (-47766206894795307869442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
end AlphaSmallPowerRowTable
namespace alphaSmallPower
open AlphaSmallPowerRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 16) || [16,17,18,19].contains i
def active1 (i : ℕ) : Bool := (i < 16) || [16,17,18,20].contains i
def active2 (i : ℕ) : Bool := (i < 16) || [16,17,19,21].contains i
def active3 (i : ℕ) : Bool := (i < 16) || [16,17,20,21].contains i
def active4 (i : ℕ) : Bool := (i < 16) || [16,18,19,22].contains i
def active5 (i : ℕ) : Bool := (i < 16) || [16,18,20,22].contains i
def active6 (i : ℕ) : Bool := (i < 16) || [16,19,21,22].contains i
def active7 (i : ℕ) : Bool := (i < 16) || [16,20,21,22].contains i
def active8 (i : ℕ) : Bool := (i < 16) || [17,18,19,23].contains i
def active9 (i : ℕ) : Bool := (i < 16) || [17,18,20,23].contains i
def active10 (i : ℕ) : Bool := (i < 16) || [17,19,21,23].contains i
def active11 (i : ℕ) : Bool := (i < 16) || [17,20,21,23].contains i
def active12 (i : ℕ) : Bool := (i < 16) || [18,19,22,23].contains i
def active13 (i : ℕ) : Bool := (i < 16) || [18,20,22,23].contains i
def active14 (i : ℕ) : Bool := (i < 16) || [19,21,22,23].contains i
def active15 (i : ℕ) : Bool := (i < 16) || [20,21,22,23].contains i
def active16 (i : ℕ) : Bool := (i < 16) || [17,18,19,24].contains i
def active17 (i : ℕ) : Bool := (i < 16) || [17,18,20,24].contains i
def active18 (i : ℕ) : Bool := (i < 16) || [17,19,21,24].contains i
def active19 (i : ℕ) : Bool := (i < 16) || [17,20,21,24].contains i
def active20 (i : ℕ) : Bool := (i < 16) || [18,19,22,24].contains i
def active21 (i : ℕ) : Bool := (i < 16) || [18,20,22,24].contains i
def active22 (i : ℕ) : Bool := (i < 16) || [19,21,22,24].contains i
def active23 (i : ℕ) : Bool := (i < 16) || [20,21,22,24].contains i
def active24 (i : ℕ) : Bool := (i < 16) || [17,18,19,25].contains i
def active25 (i : ℕ) : Bool := (i < 16) || [17,18,20,25].contains i
def active26 (i : ℕ) : Bool := (i < 16) || [17,19,21,25].contains i
def active27 (i : ℕ) : Bool := (i < 16) || [17,20,21,25].contains i
def active28 (i : ℕ) : Bool := (i < 16) || [18,19,22,25].contains i
def active29 (i : ℕ) : Bool := (i < 16) || [18,20,22,25].contains i
def active30 (i : ℕ) : Bool := (i < 16) || [19,21,22,25].contains i
def active31 (i : ℕ) : Bool := (i < 16) || [20,21,22,25].contains i
def active32 (i : ℕ) : Bool := (i < 16) || [17,18,19,26].contains i
def active33 (i : ℕ) : Bool := (i < 16) || [17,18,20,26].contains i
def active34 (i : ℕ) : Bool := (i < 16) || [17,19,21,26].contains i
def active35 (i : ℕ) : Bool := (i < 16) || [17,20,21,26].contains i
def active36 (i : ℕ) : Bool := (i < 16) || [18,19,22,26].contains i
def active37 (i : ℕ) : Bool := (i < 16) || [18,20,22,26].contains i
def active38 (i : ℕ) : Bool := (i < 16) || [19,21,22,26].contains i
def active39 (i : ℕ) : Bool := (i < 16) || [20,21,22,26].contains i
def active40 (i : ℕ) : Bool := (i < 16) || [17,18,19,27].contains i
def active41 (i : ℕ) : Bool := (i < 16) || [17,18,20,27].contains i
def active42 (i : ℕ) : Bool := (i < 16) || [17,19,21,27].contains i
def active43 (i : ℕ) : Bool := (i < 16) || [17,20,21,27].contains i
def active44 (i : ℕ) : Bool := (i < 16) || [18,19,22,27].contains i
def active45 (i : ℕ) : Bool := (i < 16) || [18,20,22,27].contains i
def active46 (i : ℕ) : Bool := (i < 16) || [19,21,22,27].contains i
def active47 (i : ℕ) : Bool := (i < 16) || [20,21,22,27].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 16
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(9,1560),(10,1440),(11,120),(12,-240),(13,160),(15,240),(16,17),(17,960),(19,240)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(1560,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(120,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(960,AlphaSmallPowerRowTable.r17.form),(240,AlphaSmallPowerRowTable.r19.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 2801459183 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(8,240),(9,1560),(10,1440),(12,-240),(13,160),(15,240),(16,17),(17,960),(20,120)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(240,AlphaSmallPowerRowTable.r8.form),(1560,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(960,AlphaSmallPowerRowTable.r17.form),(120,AlphaSmallPowerRowTable.r20.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 2801459183 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(9,1560),(10,1440),(11,120),(12,-240),(13,160),(15,240),(16,17),(17,960),(19,240)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(1560,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(120,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(960,AlphaSmallPowerRowTable.r17.form),(240,AlphaSmallPowerRowTable.r19.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 2801459183 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(8,240),(9,1560),(10,1440),(12,-240),(13,160),(15,240),(16,17),(17,960),(20,120)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(240,AlphaSmallPowerRowTable.r8.form),(1560,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(960,AlphaSmallPowerRowTable.r17.form),(120,AlphaSmallPowerRowTable.r20.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 2801459183 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(9,120),(10,1440),(11,600),(12,-240),(13,160),(15,240),(16,17),(19,240),(22,960)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(120,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(600,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(240,AlphaSmallPowerRowTable.r19.form),(960,AlphaSmallPowerRowTable.r22.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 2801458703 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(8,240),(9,120),(10,1440),(11,480),(12,-240),(13,160),(15,240),(16,17),(20,120),(22,960)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(240,AlphaSmallPowerRowTable.r8.form),(120,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(480,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(120,AlphaSmallPowerRowTable.r20.form),(960,AlphaSmallPowerRowTable.r22.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 2801458703 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(9,120),(10,1440),(11,600),(12,-240),(13,160),(15,240),(16,17),(19,240),(22,960)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(120,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(600,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(240,AlphaSmallPowerRowTable.r19.form),(960,AlphaSmallPowerRowTable.r22.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 2801458703 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,44980),(3,2720),(5,-2720),(6,4480),(7,160),(8,240),(9,120),(10,1440),(11,480),(12,-240),(13,160),(15,240),(16,17),(20,120),(22,960)]
private def b0wq : List (ℤ × Form) := [(44980,AlphaSmallPowerRowTable.r1.form),(2720,AlphaSmallPowerRowTable.r3.form),(-2720,AlphaSmallPowerRowTable.r5.form),(4480,AlphaSmallPowerRowTable.r6.form),(160,AlphaSmallPowerRowTable.r7.form),(240,AlphaSmallPowerRowTable.r8.form),(120,AlphaSmallPowerRowTable.r9.form),(1440,AlphaSmallPowerRowTable.r10.form),(480,AlphaSmallPowerRowTable.r11.form),(-240,AlphaSmallPowerRowTable.r12.form),(160,AlphaSmallPowerRowTable.r13.form),(240,AlphaSmallPowerRowTable.r15.form),(17,AlphaSmallPowerRowTable.r16.form),(120,AlphaSmallPowerRowTable.r20.form),(960,AlphaSmallPowerRowTable.r22.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 2801458703 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(9,3081),(10,2844),(11,237),(12,-474),(13,316),(15,474),(17,1896),(19,474),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(3081,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(237,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(1896,AlphaSmallPowerRowTable.r17.form),(474,AlphaSmallPowerRowTable.r19.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 5605282625 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(8,474),(9,3081),(10,2844),(12,-474),(13,316),(15,474),(17,1896),(20,237),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(474,AlphaSmallPowerRowTable.r8.form),(3081,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(1896,AlphaSmallPowerRowTable.r17.form),(237,AlphaSmallPowerRowTable.r20.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 5605282625 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(9,3081),(10,2844),(11,237),(12,-474),(13,316),(15,474),(17,1896),(19,474),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(3081,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(237,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(1896,AlphaSmallPowerRowTable.r17.form),(474,AlphaSmallPowerRowTable.r19.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 5605282625 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(8,474),(9,3081),(10,2844),(12,-474),(13,316),(15,474),(17,1896),(20,237),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(474,AlphaSmallPowerRowTable.r8.form),(3081,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(1896,AlphaSmallPowerRowTable.r17.form),(237,AlphaSmallPowerRowTable.r20.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 5605282625 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(9,237),(10,2844),(11,1185),(12,-474),(13,316),(15,474),(19,474),(22,1896),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(237,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(1185,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(474,AlphaSmallPowerRowTable.r19.form),(1896,AlphaSmallPowerRowTable.r22.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 5605281677 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(8,474),(9,237),(10,2844),(11,948),(12,-474),(13,316),(15,474),(20,237),(22,1896),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(474,AlphaSmallPowerRowTable.r8.form),(237,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(948,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(237,AlphaSmallPowerRowTable.r20.form),(1896,AlphaSmallPowerRowTable.r22.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 5605281677 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(9,237),(10,2844),(11,1185),(12,-474),(13,316),(15,474),(19,474),(22,1896),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(237,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(1185,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(474,AlphaSmallPowerRowTable.r19.form),(1896,AlphaSmallPowerRowTable.r22.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 5605281677 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(1,89864),(3,5440),(4,34),(5,-5440),(6,8882),(7,316),(8,474),(9,237),(10,2844),(11,948),(12,-474),(13,316),(15,474),(20,237),(22,1896),(23,34)]
private def b0wq : List (ℤ × Form) := [(89864,AlphaSmallPowerRowTable.r1.form),(5440,AlphaSmallPowerRowTable.r3.form),(34,AlphaSmallPowerRowTable.r4.form),(-5440,AlphaSmallPowerRowTable.r5.form),(8882,AlphaSmallPowerRowTable.r6.form),(316,AlphaSmallPowerRowTable.r7.form),(474,AlphaSmallPowerRowTable.r8.form),(237,AlphaSmallPowerRowTable.r9.form),(2844,AlphaSmallPowerRowTable.r10.form),(948,AlphaSmallPowerRowTable.r11.form),(-474,AlphaSmallPowerRowTable.r12.form),(316,AlphaSmallPowerRowTable.r13.form),(474,AlphaSmallPowerRowTable.r15.form),(237,AlphaSmallPowerRowTable.r20.form),(1896,AlphaSmallPowerRowTable.r22.form),(34,AlphaSmallPowerRowTable.r23.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 5605281677 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(9,1349908814393660),(10,1349908814393660),(14,337477203598415),(15,337477203598415),(17,1349908814393660),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1349908814393660,AlphaSmallPowerRowTable.r9.form),(1349908814393660,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(1349908814393660,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 68101998225276856269 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(9,1349908814393660),(10,1349908814393660),(14,337477203598415),(15,337477203598415),(17,1349908814393660),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1349908814393660,AlphaSmallPowerRowTable.r9.form),(1349908814393660,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(1349908814393660,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 68101998225276856269 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(9,1349908814393660),(10,1349908814393660),(14,337477203598415),(15,337477203598415),(17,1349908814393660),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1349908814393660,AlphaSmallPowerRowTable.r9.form),(1349908814393660,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(1349908814393660,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 68101998225276856269 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(9,1349908814393660),(10,1349908814393660),(14,337477203598415),(15,337477203598415),(17,1349908814393660),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1349908814393660,AlphaSmallPowerRowTable.r9.form),(1349908814393660,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(1349908814393660,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 68101998225276856269 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(10,1687386017992075),(11,337477203598415),(14,337477203598415),(15,337477203598415),(18,337477203598415),(22,1012431610795245),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1687386017992075,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r11.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(337477203598415,AlphaSmallPowerRowTable.r18.form),(1012431610795245,AlphaSmallPowerRowTable.r22.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 68101323270869659439 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,5964101280107640),(1,1604777544157654),(2,4708424560),(4,-4330922814895838),(5,5962028001004356),(6,393758035481972),(7,337477203598415),(8,337477203598415),(10,1687386017992075),(11,337477203598415),(14,337477203598415),(15,337477203598415),(18,337477203598415),(22,1012431610795245),(24,1)]
private def b0wq : List (ℤ × Form) := [(5964101280107640,AlphaSmallPowerRowTable.r0.form),(1604777544157654,AlphaSmallPowerRowTable.r1.form),(4708424560,AlphaSmallPowerRowTable.r2.form),(-4330922814895838,AlphaSmallPowerRowTable.r4.form),(5962028001004356,AlphaSmallPowerRowTable.r5.form),(393758035481972,AlphaSmallPowerRowTable.r6.form),(337477203598415,AlphaSmallPowerRowTable.r7.form),(337477203598415,AlphaSmallPowerRowTable.r8.form),(1687386017992075,AlphaSmallPowerRowTable.r10.form),(337477203598415,AlphaSmallPowerRowTable.r11.form),(337477203598415,AlphaSmallPowerRowTable.r14.form),(337477203598415,AlphaSmallPowerRowTable.r15.form),(337477203598415,AlphaSmallPowerRowTable.r18.form),(1012431610795245,AlphaSmallPowerRowTable.r22.form),(1,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 68101323270869659439 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,137174329442475720),(1,9911707227752842),(2,108293764880),(4,-99611224742604274),(5,137126644023100188),(6,4331753965707546),(7,4724680850377810),(10,32397811545447840),(11,14174042551133430),(12,-6074589664771470),(13,2699817628787320),(15,6074589664771470),(19,6074589664771470),(21,1012431610795245),(22,23285927048290635),(24,23)]
private def b0wq : List (ℤ × Form) := [(137174329442475720,AlphaSmallPowerRowTable.r0.form),(9911707227752842,AlphaSmallPowerRowTable.r1.form),(108293764880,AlphaSmallPowerRowTable.r2.form),(-99611224742604274,AlphaSmallPowerRowTable.r4.form),(137126644023100188,AlphaSmallPowerRowTable.r5.form),(4331753965707546,AlphaSmallPowerRowTable.r6.form),(4724680850377810,AlphaSmallPowerRowTable.r7.form),(32397811545447840,AlphaSmallPowerRowTable.r10.form),(14174042551133430,AlphaSmallPowerRowTable.r11.form),(-6074589664771470,AlphaSmallPowerRowTable.r12.form),(2699817628787320,AlphaSmallPowerRowTable.r13.form),(6074589664771470,AlphaSmallPowerRowTable.r15.form),(6074589664771470,AlphaSmallPowerRowTable.r19.form),(1012431610795245,AlphaSmallPowerRowTable.r21.form),(23285927048290635,AlphaSmallPowerRowTable.r22.form),(23,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 784037691179456693782 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,137174329442475720),(1,9911707227752842),(2,108293764880),(4,-99611224742604274),(5,137126644023100188),(6,4331753965707546),(7,4724680850377810),(8,6074589664771470),(10,32397811545447840),(11,11136747718747695),(12,-6074589664771470),(13,2699817628787320),(15,6074589664771470),(20,3037294832385735),(21,1012431610795245),(22,23285927048290635),(24,23)]
private def b0wq : List (ℤ × Form) := [(137174329442475720,AlphaSmallPowerRowTable.r0.form),(9911707227752842,AlphaSmallPowerRowTable.r1.form),(108293764880,AlphaSmallPowerRowTable.r2.form),(-99611224742604274,AlphaSmallPowerRowTable.r4.form),(137126644023100188,AlphaSmallPowerRowTable.r5.form),(4331753965707546,AlphaSmallPowerRowTable.r6.form),(4724680850377810,AlphaSmallPowerRowTable.r7.form),(6074589664771470,AlphaSmallPowerRowTable.r8.form),(32397811545447840,AlphaSmallPowerRowTable.r10.form),(11136747718747695,AlphaSmallPowerRowTable.r11.form),(-6074589664771470,AlphaSmallPowerRowTable.r12.form),(2699817628787320,AlphaSmallPowerRowTable.r13.form),(6074589664771470,AlphaSmallPowerRowTable.r15.form),(3037294832385735,AlphaSmallPowerRowTable.r20.form),(1012431610795245,AlphaSmallPowerRowTable.r21.form),(23285927048290635,AlphaSmallPowerRowTable.r22.form),(23,AlphaSmallPowerRowTable.r24.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 784037691179456693782 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(9,5399625923768316),(10,5399625923768316),(14,1349906480942079),(15,1349906480942079),(17,5399625923768316),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(5399625923768316,AlphaSmallPowerRowTable.r9.form),(5399625923768316,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(5399625923768316,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 272537271632732355975 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(9,5399625923768316),(10,5399625923768316),(14,1349906480942079),(15,1349906480942079),(17,5399625923768316),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(5399625923768316,AlphaSmallPowerRowTable.r9.form),(5399625923768316,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(5399625923768316,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 272537271632732355975 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(9,5399625923768316),(10,5399625923768316),(14,1349906480942079),(15,1349906480942079),(17,5399625923768316),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(5399625923768316,AlphaSmallPowerRowTable.r9.form),(5399625923768316,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(5399625923768316,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 272537271632732355975 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(9,5399625923768316),(10,5399625923768316),(14,1349906480942079),(15,1349906480942079),(17,5399625923768316),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(5399625923768316,AlphaSmallPowerRowTable.r9.form),(5399625923768316,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(5399625923768316,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 272537271632732355975 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(10,6749532404710395),(11,1349906480942079),(14,1349906480942079),(15,1349906480942079),(18,1349906480942079),(22,4049719442826237),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(6749532404710395,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r11.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(1349906480942079,AlphaSmallPowerRowTable.r18.form),(4049719442826237,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 272534571819770471817 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,23856402710926080),(1,6419776640325056),(2,36410574720),(4,-17323689509882784),(5,23848127172228936),(6,1575001223306322),(7,1349906480942079),(8,1349906480942079),(10,6749532404710395),(11,1349906480942079),(14,1349906480942079),(15,1349906480942079),(18,1349906480942079),(22,4049719442826237),(25,4)]
private def b0wq : List (ℤ × Form) := [(23856402710926080,AlphaSmallPowerRowTable.r0.form),(6419776640325056,AlphaSmallPowerRowTable.r1.form),(36410574720,AlphaSmallPowerRowTable.r2.form),(-17323689509882784,AlphaSmallPowerRowTable.r4.form),(23848127172228936,AlphaSmallPowerRowTable.r5.form),(1575001223306322,AlphaSmallPowerRowTable.r6.form),(1349906480942079,AlphaSmallPowerRowTable.r7.form),(1349906480942079,AlphaSmallPowerRowTable.r8.form),(6749532404710395,AlphaSmallPowerRowTable.r10.form),(1349906480942079,AlphaSmallPowerRowTable.r11.form),(1349906480942079,AlphaSmallPowerRowTable.r14.form),(1349906480942079,AlphaSmallPowerRowTable.r15.form),(1349906480942079,AlphaSmallPowerRowTable.r18.form),(4049719442826237,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 272534571819770471817 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,548697262351299840),(1,39662344252109968),(2,837443218560),(4,-398444858727304032),(5,548506924961265528),(6,17326337402856300),(7,18898690733189106),(10,129591022170439584),(11,56696072199567318),(12,-24298316656957422),(13,10799251847536632),(15,24298316656957422),(19,24298316656957422),(21,4049719442826237),(22,93143547185003451),(25,92)]
private def b0wq : List (ℤ × Form) := [(548697262351299840,AlphaSmallPowerRowTable.r0.form),(39662344252109968,AlphaSmallPowerRowTable.r1.form),(837443218560,AlphaSmallPowerRowTable.r2.form),(-398444858727304032,AlphaSmallPowerRowTable.r4.form),(548506924961265528,AlphaSmallPowerRowTable.r5.form),(17326337402856300,AlphaSmallPowerRowTable.r6.form),(18898690733189106,AlphaSmallPowerRowTable.r7.form),(129591022170439584,AlphaSmallPowerRowTable.r10.form),(56696072199567318,AlphaSmallPowerRowTable.r11.form),(-24298316656957422,AlphaSmallPowerRowTable.r12.form),(10799251847536632,AlphaSmallPowerRowTable.r13.form),(24298316656957422,AlphaSmallPowerRowTable.r15.form),(24298316656957422,AlphaSmallPowerRowTable.r19.form),(4049719442826237,AlphaSmallPowerRowTable.r21.form),(93143547185003451,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 3139129584735644262972 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,548697262351299840),(1,39662344252109968),(2,837443218560),(4,-398444858727304032),(5,548506924961265528),(6,17326337402856300),(7,18898690733189106),(8,24298316656957422),(10,129591022170439584),(11,44546913871088607),(12,-24298316656957422),(13,10799251847536632),(15,24298316656957422),(20,12149158328478711),(21,4049719442826237),(22,93143547185003451),(25,92)]
private def b0wq : List (ℤ × Form) := [(548697262351299840,AlphaSmallPowerRowTable.r0.form),(39662344252109968,AlphaSmallPowerRowTable.r1.form),(837443218560,AlphaSmallPowerRowTable.r2.form),(-398444858727304032,AlphaSmallPowerRowTable.r4.form),(548506924961265528,AlphaSmallPowerRowTable.r5.form),(17326337402856300,AlphaSmallPowerRowTable.r6.form),(18898690733189106,AlphaSmallPowerRowTable.r7.form),(24298316656957422,AlphaSmallPowerRowTable.r8.form),(129591022170439584,AlphaSmallPowerRowTable.r10.form),(44546913871088607,AlphaSmallPowerRowTable.r11.form),(-24298316656957422,AlphaSmallPowerRowTable.r12.form),(10799251847536632,AlphaSmallPowerRowTable.r13.form),(24298316656957422,AlphaSmallPowerRowTable.r15.form),(12149158328478711,AlphaSmallPowerRowTable.r20.form),(4049719442826237,AlphaSmallPowerRowTable.r21.form),(93143547185003451,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r25.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 3139129584735644262972 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(9,10799270509749596),(10,10799270509749596),(14,2699817627437399),(15,2699817627437399),(17,10799270509749596),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(10799270509749596,AlphaSmallPowerRowTable.r9.form),(10799270509749596,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(10799270509749596,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 544815985529568322391 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(9,10799270509749596),(10,10799270509749596),(14,2699817627437399),(15,2699817627437399),(17,10799270509749596),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(10799270509749596,AlphaSmallPowerRowTable.r9.form),(10799270509749596,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(10799270509749596,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 544815985529568322391 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(9,10799270509749596),(10,10799270509749596),(14,2699817627437399),(15,2699817627437399),(17,10799270509749596),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(10799270509749596,AlphaSmallPowerRowTable.r9.form),(10799270509749596,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(10799270509749596,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 544815985529568322391 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(9,10799270509749596),(10,10799270509749596),(14,2699817627437399),(15,2699817627437399),(17,10799270509749596),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(10799270509749596,AlphaSmallPowerRowTable.r9.form),(10799270509749596,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(10799270509749596,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 544815985529568322391 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(10,13499088137186995),(11,2699817627437399),(14,2699817627437399),(15,2699817627437399),(18,2699817627437399),(22,8099452882312197),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(13499088137186995,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r11.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(2699817627437399,AlphaSmallPowerRowTable.r18.form),(8099452882312197,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 544810585894313447593 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,47712810217004640),(1,12838220346841952),(2,37667396480),(4,-34647382501842936),(5,47696223984186680),(6,3150064282280650),(7,2699817627437399),(8,2699817627437399),(10,13499088137186995),(11,2699817627437399),(14,2699817627437399),(15,2699817627437399),(18,2699817627437399),(22,8099452882312197),(26,4)]
private def b0wq : List (ℤ × Form) := [(47712810217004640,AlphaSmallPowerRowTable.r0.form),(12838220346841952,AlphaSmallPowerRowTable.r1.form),(37667396480,AlphaSmallPowerRowTable.r2.form),(-34647382501842936,AlphaSmallPowerRowTable.r4.form),(47696223984186680,AlphaSmallPowerRowTable.r5.form),(3150064282280650,AlphaSmallPowerRowTable.r6.form),(2699817627437399,AlphaSmallPowerRowTable.r7.form),(2699817627437399,AlphaSmallPowerRowTable.r8.form),(13499088137186995,AlphaSmallPowerRowTable.r10.form),(2699817627437399,AlphaSmallPowerRowTable.r11.form),(2699817627437399,AlphaSmallPowerRowTable.r14.form),(2699817627437399,AlphaSmallPowerRowTable.r15.form),(2699817627437399,AlphaSmallPowerRowTable.r18.form),(8099452882312197,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 544810585894313447593 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,1097394634991106720),(1,79293657782372976),(2,866350119040),(4,-796889797542387528),(5,1097013151636293640),(6,34654031708331364),(7,37797446784123586),(10,259182492233990304),(11,113392340352370758),(12,-48596717293873182),(13,21598541019499192),(15,48596717293873182),(19,48596717293873182),(21,8099452882312197),(22,186287416293180531),(26,92)]
private def b0wq : List (ℤ × Form) := [(1097394634991106720,AlphaSmallPowerRowTable.r0.form),(79293657782372976,AlphaSmallPowerRowTable.r1.form),(866350119040,AlphaSmallPowerRowTable.r2.form),(-796889797542387528,AlphaSmallPowerRowTable.r4.form),(1097013151636293640,AlphaSmallPowerRowTable.r5.form),(34654031708331364,AlphaSmallPowerRowTable.r6.form),(37797446784123586,AlphaSmallPowerRowTable.r7.form),(259182492233990304,AlphaSmallPowerRowTable.r10.form),(113392340352370758,AlphaSmallPowerRowTable.r11.form),(-48596717293873182,AlphaSmallPowerRowTable.r12.form),(21598541019499192,AlphaSmallPowerRowTable.r13.form),(48596717293873182,AlphaSmallPowerRowTable.r15.form),(48596717293873182,AlphaSmallPowerRowTable.r19.form),(8099452882312197,AlphaSmallPowerRowTable.r21.form),(186287416293180531,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 6272301526294044731300 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,1097394634991106720),(1,79293657782372976),(2,866350119040),(4,-796889797542387528),(5,1097013151636293640),(6,34654031708331364),(7,37797446784123586),(8,48596717293873182),(10,259182492233990304),(11,89093981705434167),(12,-48596717293873182),(13,21598541019499192),(15,48596717293873182),(20,24298358646936591),(21,8099452882312197),(22,186287416293180531),(26,92)]
private def b0wq : List (ℤ × Form) := [(1097394634991106720,AlphaSmallPowerRowTable.r0.form),(79293657782372976,AlphaSmallPowerRowTable.r1.form),(866350119040,AlphaSmallPowerRowTable.r2.form),(-796889797542387528,AlphaSmallPowerRowTable.r4.form),(1097013151636293640,AlphaSmallPowerRowTable.r5.form),(34654031708331364,AlphaSmallPowerRowTable.r6.form),(37797446784123586,AlphaSmallPowerRowTable.r7.form),(48596717293873182,AlphaSmallPowerRowTable.r8.form),(259182492233990304,AlphaSmallPowerRowTable.r10.form),(89093981705434167,AlphaSmallPowerRowTable.r11.form),(-48596717293873182,AlphaSmallPowerRowTable.r12.form),(21598541019499192,AlphaSmallPowerRowTable.r13.form),(48596717293873182,AlphaSmallPowerRowTable.r15.form),(24298358646936591,AlphaSmallPowerRowTable.r20.form),(8099452882312197,AlphaSmallPowerRowTable.r21.form),(186287416293180531,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r26.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 6272301526294044731300 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(9,10799251842136948),(10,10799251842136948),(14,2699812960534237),(15,2699812960534237),(17,10799251842136948),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(10799251842136948,AlphaSmallPowerRowTable.r9.form),(10799251842136948,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(10799251842136948,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 545074542992818184189 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(9,10799251842136948),(10,10799251842136948),(14,2699812960534237),(15,2699812960534237),(17,10799251842136948),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(10799251842136948,AlphaSmallPowerRowTable.r9.form),(10799251842136948,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(10799251842136948,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 545074542992818184189 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(9,10799251842136948),(10,10799251842136948),(14,2699812960534237),(15,2699812960534237),(17,10799251842136948),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(10799251842136948,AlphaSmallPowerRowTable.r9.form),(10799251842136948,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(10799251842136948,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 545074542992818184189 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(9,10799251842136948),(10,10799251842136948),(14,2699812960534237),(15,2699812960534237),(17,10799251842136948),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(10799251842136948,AlphaSmallPowerRowTable.r9.form),(10799251842136948,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(10799251842136948,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 545074542992818184189 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(10,13499064802671185),(11,2699812960534237),(14,2699812960534237),(15,2699812960534237),(18,2699812960534237),(22,8099438881602711),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(13499064802671185,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r11.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(2699812960534237,AlphaSmallPowerRowTable.r18.form),(8099438881602711,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 545069143366897115715 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,47712805397995680),(1,12839553274230832),(2,72821149440),(4,-34647379002441800),(5,47696254320609704),(6,3150002445037518),(7,2699812960534237),(8,2699812960534237),(10,13499064802671185),(11,2699812960534237),(14,2699812960534237),(15,2699812960534237),(18,2699812960534237),(22,8099438881602711),(27,4)]
private def b0wq : List (ℤ × Form) := [(47712805397995680,AlphaSmallPowerRowTable.r0.form),(12839553274230832,AlphaSmallPowerRowTable.r1.form),(72821149440,AlphaSmallPowerRowTable.r2.form),(-34647379002441800,AlphaSmallPowerRowTable.r4.form),(47696254320609704,AlphaSmallPowerRowTable.r5.form),(3150002445037518,AlphaSmallPowerRowTable.r6.form),(2699812960534237,AlphaSmallPowerRowTable.r7.form),(2699812960534237,AlphaSmallPowerRowTable.r8.form),(13499064802671185,AlphaSmallPowerRowTable.r10.form),(2699812960534237,AlphaSmallPowerRowTable.r11.form),(2699812960534237,AlphaSmallPowerRowTable.r14.form),(2699812960534237,AlphaSmallPowerRowTable.r15.form),(2699812960534237,AlphaSmallPowerRowTable.r18.form),(8099438881602711,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 545069143366897115715 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,1097394524153900640),(1,79324688464570176),(2,1674886437120),(4,-796889717056161400),(5,1097013849374023192),(6,34652674788383596),(7,37797381447479318),(10,259182044211286752),(11,113392144342437954),(12,-48596633289616266),(13,21598503684273896),(15,48596633289616266),(19,48596633289616266),(21,8099438881602711),(22,186287094276862353),(27,92)]
private def b0wq : List (ℤ × Form) := [(1097394524153900640,AlphaSmallPowerRowTable.r0.form),(79324688464570176,AlphaSmallPowerRowTable.r1.form),(1674886437120,AlphaSmallPowerRowTable.r2.form),(-796889717056161400,AlphaSmallPowerRowTable.r4.form),(1097013849374023192,AlphaSmallPowerRowTable.r5.form),(34652674788383596,AlphaSmallPowerRowTable.r6.form),(37797381447479318,AlphaSmallPowerRowTable.r7.form),(259182044211286752,AlphaSmallPowerRowTable.r10.form),(113392144342437954,AlphaSmallPowerRowTable.r11.form),(-48596633289616266,AlphaSmallPowerRowTable.r12.form),(21598503684273896,AlphaSmallPowerRowTable.r13.form),(48596633289616266,AlphaSmallPowerRowTable.r15.form),(48596633289616266,AlphaSmallPowerRowTable.r19.form),(8099438881602711,AlphaSmallPowerRowTable.r21.form),(186287094276862353,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 6278259166329679706988 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,1097394524153900640),(1,79324688464570176),(2,1674886437120),(4,-796889717056161400),(5,1097013849374023192),(6,34652674788383596),(7,37797381447479318),(8,48596633289616266),(10,259182044211286752),(11,89093827697629821),(12,-48596633289616266),(13,21598503684273896),(15,48596633289616266),(20,24298316644808133),(21,8099438881602711),(22,186287094276862353),(27,92)]
private def b0wq : List (ℤ × Form) := [(1097394524153900640,AlphaSmallPowerRowTable.r0.form),(79324688464570176,AlphaSmallPowerRowTable.r1.form),(1674886437120,AlphaSmallPowerRowTable.r2.form),(-796889717056161400,AlphaSmallPowerRowTable.r4.form),(1097013849374023192,AlphaSmallPowerRowTable.r5.form),(34652674788383596,AlphaSmallPowerRowTable.r6.form),(37797381447479318,AlphaSmallPowerRowTable.r7.form),(48596633289616266,AlphaSmallPowerRowTable.r8.form),(259182044211286752,AlphaSmallPowerRowTable.r10.form),(89093827697629821,AlphaSmallPowerRowTable.r11.form),(-48596633289616266,AlphaSmallPowerRowTable.r12.form),(21598503684273896,AlphaSmallPowerRowTable.r13.form),(48596633289616266,AlphaSmallPowerRowTable.r15.form),(24298316644808133,AlphaSmallPowerRowTable.r20.form),(8099438881602711,AlphaSmallPowerRowTable.r21.form),(186287094276862353,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r27.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 6278259166329679706988 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
end alphaSmallPower
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaSmallPower

-- merged module BetaKernelAlphaSmallPowerRows
section Merged_BetaKernelAlphaSmallPowerRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
open AlphaSmallPowerRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaSmallPower.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaSmallPower.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaSmallPower.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (36773 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaSmallPower.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaSmallPower.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaSmallPower.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433613 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaSmallPower.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaSmallPower.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaSmallPower.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaSmallPower.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaSmallPower.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaSmallPower.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaSmallPower.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 14)) ≥ ((1572864 : ℚ) - ((3 : ℚ) * (x 10)) - (x 8) - ((9 : ℚ) * (x 3))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaSmallPower.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 19)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaSmallPower.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) ≤ (((2 : ℚ) * (x 10)) + (x 19) + ((x 15) / (2 : ℚ)) + ((10 : ℚ) * (x 3)) + ((-8 : ℚ) * (x 6))))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaSmallPower.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((210927319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaSmallPower.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaSmallPower.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaSmallPower.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaSmallPower.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaSmallPower.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaSmallPower.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaSmallPower.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((216170194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaSmallPower.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(23883137167532067343652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaSmallPower.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(23883103459339244295738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaSmallPower.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(47766274311180953965270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaSmallPower.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(47766206894795307869442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaSmallPower.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate16 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate17 x ∨ Predicate22 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate23 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate23 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate24 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate24 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate25 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate25 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate26 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate26 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate27 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate27 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i := by
    suffices proof : ∀ i : Fin 16, BetaKernel.alphaSmallPower.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower

end Merged_BetaKernelAlphaSmallPowerRows
