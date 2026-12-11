import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalSmall
section Merged_BetaKernelTerminalSmall
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalSmallRowTable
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
def r18 : Row := ⟨(n 33554432 (n 0 (n 0 (n 24 (n (-3) z z) z) (n (-24) (n (-22) z z) z)) (n (-144) (n 0 (n (-20) z z) z) (n 24 z z))) (n 0 (n (-184) z z) (n 208 (n (-40) (n 8 z z) z) (n (-16) z z)))), .le⟩
def r19 : Row := ⟨(n (-5487588728946) (n 0 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 1000000 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n (-5516487024718) (n 0 z (n 1037101 z z)) (n 1000000 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r26 : Row := ⟨(n (-5516007071693) (n 0 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 1000000 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r27 : Row := ⟨(n (-5516401470995) (n 0 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 1000000 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r28 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r29 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r30 : Row := ⟨(n 25165824 (n 0 (n 0 (n 0 (n (-3) z z) z) (n (-24) (n (-14) z z) z)) (n (-96) (n 0 (n (-20) z z) z) (n 24 z z))) (n 0 (n (-136) z z) (n 120 (n (-24) z z) z))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
end TerminalSmallRowTable
namespace terminalSmall
open TerminalSmallRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,26,27,28,30,31].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,22,26,27,28,30,31].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,23,26,27,28,30,31].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,21,24,26,27,28,30,31].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,22,24,26,27,28,30,31].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,23,24,26,27,28,30,31].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,21,25,26,27,28,30,31].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [20,22,25,26,27,28,30,31].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,27,28,30,31].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,24,25,26,27,28,30,31].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [22,24,25,26,27,28,30,31].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [23,24,25,26,27,28,30,31].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,21791765932840),(11,14459412607120),(12,21027736493620),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(20,42055472987240),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(21791765932840,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(21027736493620,TerminalSmallRowTable.r12.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(42055472987240,TerminalSmallRowTable.r20.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,21791765932840),(11,14459412607120),(12,21027736493620),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(20,42055472987240),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(21791765932840,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(21027736493620,TerminalSmallRowTable.r12.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(42055472987240,TerminalSmallRowTable.r20.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,21791765932840),(11,14459412607120),(12,21027736493620),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(20,42055472987240),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(21791765932840,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(21027736493620,TerminalSmallRowTable.r12.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(42055472987240,TerminalSmallRowTable.r20.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,63847238920080),(11,14459412607120),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(24,21027736493620),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(63847238920080,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(21027736493620,TerminalSmallRowTable.r24.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,63847238920080),(11,14459412607120),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(24,21027736493620),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(63847238920080,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(21027736493620,TerminalSmallRowTable.r24.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,175374549203160),(2,61011214534240),(5,-272699192000000),(8,35487149100740),(9,7281029814640),(10,63847238920080),(11,14459412607120),(13,-111707006354600),(14,42055472987240),(15,21791765932840),(16,69651533367360),(17,14510736118200),(18,178176482035),(19,59382752),(24,21027736493620),(26,213316440),(30,2723970741605)]
private def b0wq : List (ℤ × Form) := [(175374549203160,TerminalSmallRowTable.r0.form),(61011214534240,TerminalSmallRowTable.r2.form),(-272699192000000,TerminalSmallRowTable.r5.form),(35487149100740,TerminalSmallRowTable.r8.form),(7281029814640,TerminalSmallRowTable.r9.form),(63847238920080,TerminalSmallRowTable.r10.form),(14459412607120,TerminalSmallRowTable.r11.form),(-111707006354600,TerminalSmallRowTable.r13.form),(42055472987240,TerminalSmallRowTable.r14.form),(21791765932840,TerminalSmallRowTable.r15.form),(69651533367360,TerminalSmallRowTable.r16.form),(14510736118200,TerminalSmallRowTable.r17.form),(178176482035,TerminalSmallRowTable.r18.form),(59382752,TerminalSmallRowTable.r19.form),(21027736493620,TerminalSmallRowTable.r24.form),(213316440,TerminalSmallRowTable.r26.form),(2723970741605,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 1734687590389565068 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,2000000),(11,1000000),(12,1750000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(20,3500000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(2000000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(1750000,TerminalSmallRowTable.r12.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(3500000,TerminalSmallRowTable.r20.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,2000000),(11,1000000),(12,1750000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(20,3500000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(2000000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(1750000,TerminalSmallRowTable.r12.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(3500000,TerminalSmallRowTable.r20.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,2000000),(11,1000000),(12,1750000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(20,3500000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(2000000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(1750000,TerminalSmallRowTable.r12.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(3500000,TerminalSmallRowTable.r20.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,5500000),(11,1000000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(24,1750000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(5500000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(1750000,TerminalSmallRowTable.r24.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,5500000),(11,1000000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(24,1750000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(5500000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(1750000,TerminalSmallRowTable.r24.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,28848397),(1,7422830),(2,7405283),(3,23),(5,-23000000),(8,2750000),(9,750000),(10,5500000),(11,1000000),(13,-9500000),(14,3500000),(15,2000000),(16,6000000),(17,1250000),(24,1750000),(26,23),(30,250000)]
private def b0wq : List (ℤ × Form) := [(28848397,TerminalSmallRowTable.r0.form),(7422830,TerminalSmallRowTable.r1.form),(7405283,TerminalSmallRowTable.r2.form),(23,TerminalSmallRowTable.r3.form),(-23000000,TerminalSmallRowTable.r5.form),(2750000,TerminalSmallRowTable.r8.form),(750000,TerminalSmallRowTable.r9.form),(5500000,TerminalSmallRowTable.r10.form),(1000000,TerminalSmallRowTable.r11.form),(-9500000,TerminalSmallRowTable.r13.form),(3500000,TerminalSmallRowTable.r14.form),(2000000,TerminalSmallRowTable.r15.form),(6000000,TerminalSmallRowTable.r16.form),(1250000,TerminalSmallRowTable.r17.form),(1750000,TerminalSmallRowTable.r24.form),(23,TerminalSmallRowTable.r26.form),(250000,TerminalSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 9455601061 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
end terminalSmall
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalSmall

-- merged module BetaKernelTerminalSmallRows
section Merged_BetaKernelTerminalSmallRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
open TerminalSmallRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalSmall.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalSmall.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalSmall.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalSmall.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (45000 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalSmall.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalSmall.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalSmall.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433453 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalSmall.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalSmall.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalSmall.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalSmall.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalSmall.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalSmall.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalSmall.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalSmall.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalSmall.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalSmall.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalSmall.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((24 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((20 : ℚ) * ((x 17) + (x 19))) + ((3 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((16 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + ((184 : ℚ) * (x 4)) + ((144 : ℚ) * (x 5)) + ((-24 : ℚ) * (x 7)) + ((-208 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalSmall.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(5487588728946 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((-(72015 : ℚ)) * (x 4))) + ((-(72015 : ℚ)) * (x 5))) + ((-(1572315 : ℚ)) * (x 6))) + ((-(72015 : ℚ)) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalSmall.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalSmall.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalSmall.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalSmall.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalSmall.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalSmall.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((((((-(5516487024718 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((1359185 : ℚ) * (x 4))) + ((1037101 : ℚ) * (x 5))) + ((-(1782624 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((-(5516007071693 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2732539 : ℚ) * (x 4))) + ((1366210 : ℚ) * (x 5))) + ((-(982379 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(5516401470995 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2739543 : ℚ) * (x 4))) + ((1369712 : ℚ) * (x 5))) + ((-(879121 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalSmall.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((((((25165824 : ℚ) + ((-(136 : ℚ)) * (x 4))) + ((-(96 : ℚ)) * (x 5))) + ((120 : ℚ) * (x 6))) + ((-(24 : ℚ)) * (x 10))) + ((-(24 : ℚ)) * (x 11))) + ((24 : ℚ) * (x 13))) + ((-(3 : ℚ)) * (x 15))) + ((-(20 : ℚ)) * (x 17))) + ((-(14 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.terminalSmall.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((x 16) ≥ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.terminalSmall.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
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
  row30 : Predicate30 x
  row31 : Predicate31 x
def PriceFailure (x : ℕ → ℚ) : Prop := (Predicate19 x ∨ Predicate25 x) ∧ Predicate26 x ∧ Predicate27 x ∧ Predicate28 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalSmall.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active0] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalSmall.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active1] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalSmall.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active2] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalSmall.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active3] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalSmall.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active4] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate19 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalSmall.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active5] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalSmall.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active6] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalSmall.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active7] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalSmall.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active8] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalSmall.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active9] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalSmall.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active10] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31

private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i) (e30 : BetaKernel.terminalSmall.Holds x 30) (e31 : BetaKernel.terminalSmall.Holds x 31)
    (p : Predicate25 x) (pu0 : Predicate26 x) (pu1 : Predicate27 x) (pu2 : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalSmall.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalSmall.active11] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact predicate26 x hx pu0
  · exact predicate27 x hx pu1
  · exact predicate28 x hx pu2
  · exact e30
  · exact e31
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) (rows2 : FourthUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalSmall.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalSmall.Holds x i.val by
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
  rcases rows0 with ⟨p|p, pu0, pu1, pu2⟩ <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u
  · exact exclude_case0 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case1 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case2 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case3 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case4 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case5 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case6 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case7 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case8 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case9 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case10 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
  · exact exclude_case11 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p pu0 pu1 pu2 h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall

end Merged_BetaKernelTerminalSmallRows
