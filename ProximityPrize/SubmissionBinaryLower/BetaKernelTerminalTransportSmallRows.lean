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
def r4 : Row := ⟨(n (-40659) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433533) (n 1 (n 2 z z) z) z), .lt⟩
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
def r19 : Row := ⟨(n 210447319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 215690194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r26 : Row := ⟨(n (-23888263069523649583652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r27 : Row := ⟨(n (-23888229571294894695738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r28 : Row := ⟨(n (-47776526115158992525270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r29 : Row := ⟨(n (-47776459118701482749442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
def r30 : Row := ⟨(n 25165824 (n 0 (n 0 (n 0 (n (-9) z z) z) (n (-24) (n (-1) z z) z)) (n (-96) (n 0 (n (-19) z z) z) (n 24 z z))) (n 0 (n (-134) z z) (n 126 (n (-24) z z) z))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
end TerminalTransportSmallRowTable
namespace terminalTransportSmall
open TerminalTransportSmallRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,30,31].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,22,30,31].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,23,30,31].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,21,24,30,31].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,22,24,30,31].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,23,24,30,31].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,21,25,30,31].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [20,22,25,30,31].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,23,25,30,31].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,24,25,30,31].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [22,24,25,30,31].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [23,24,25,30,31].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [20,21,26,30,31].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [20,22,26,30,31].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [20,23,26,30,31].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [21,24,26,30,31].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [22,24,26,30,31].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [23,24,26,30,31].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [20,21,27,30,31].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [20,22,27,30,31].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [20,23,27,30,31].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [21,24,27,30,31].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [22,24,27,30,31].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [23,24,27,30,31].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,28,30,31].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,22,28,30,31].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,23,28,30,31].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [21,24,28,30,31].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [22,24,28,30,31].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [23,24,28,30,31].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [20,21,29,30,31].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [20,22,29,30,31].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,23,29,30,31].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [21,24,29,30,31].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [22,24,29,30,31].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [23,24,29,30,31].contains i
def active (branch : Fin 36) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35] branch
def Satisfies (branch : Fin 36) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,1025),(12,630),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(20,1260),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(1025,TerminalTransportSmallRowTable.r10.form),(630,TerminalTransportSmallRowTable.r12.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(1260,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,1025),(12,630),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(20,1260),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(1025,TerminalTransportSmallRowTable.r10.form),(630,TerminalTransportSmallRowTable.r12.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(1260,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,1025),(12,630),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(20,1260),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(1025,TerminalTransportSmallRowTable.r10.form),(630,TerminalTransportSmallRowTable.r12.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(1260,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,2285),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(24,630),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(2285,TerminalTransportSmallRowTable.r10.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(630,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,2285),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(24,630),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(2285,TerminalTransportSmallRowTable.r10.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(630,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,4100),(2,107280),(4,5920),(6,-22740),(7,11370),(8,630),(9,175),(10,2285),(13,-3780),(14,1260),(15,1025),(16,2520),(17,850),(18,55),(19,37),(24,630),(30,50)]
private def b0wq : List (ℤ × Form) := [(4100,TerminalTransportSmallRowTable.r1.form),(107280,TerminalTransportSmallRowTable.r2.form),(5920,TerminalTransportSmallRowTable.r4.form),(-22740,TerminalTransportSmallRowTable.r6.form),(11370,TerminalTransportSmallRowTable.r7.form),(630,TerminalTransportSmallRowTable.r8.form),(175,TerminalTransportSmallRowTable.r9.form),(2285,TerminalTransportSmallRowTable.r10.form),(-3780,TerminalTransportSmallRowTable.r13.form),(1260,TerminalTransportSmallRowTable.r14.form),(1025,TerminalTransportSmallRowTable.r15.form),(2520,TerminalTransportSmallRowTable.r16.form),(850,TerminalTransportSmallRowTable.r17.form),(55,TerminalTransportSmallRowTable.r18.form),(37,TerminalTransportSmallRowTable.r19.form),(630,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 5720394678 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,16195),(12,9954),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(20,19908),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(16195,TerminalTransportSmallRowTable.r10.form),(9954,TerminalTransportSmallRowTable.r12.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(19908,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,16195),(12,9954),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(20,19908),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(16195,TerminalTransportSmallRowTable.r10.form),(9954,TerminalTransportSmallRowTable.r12.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(19908,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,16195),(12,9954),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(20,19908),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(16195,TerminalTransportSmallRowTable.r10.form),(9954,TerminalTransportSmallRowTable.r12.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(19908,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,36103),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(24,9954),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(36103,TerminalTransportSmallRowTable.r10.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(9954,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,36103),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(24,9954),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(36103,TerminalTransportSmallRowTable.r10.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(9954,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(1,64780),(2,1712932),(4,94720),(5,592),(6,-360476),(7,180238),(8,9954),(9,2765),(10,36103),(13,-59724),(14,19908),(15,16195),(16,39816),(17,13430),(18,869),(24,9954),(25,592),(30,790)]
private def b0wq : List (ℤ × Form) := [(64780,TerminalTransportSmallRowTable.r1.form),(1712932,TerminalTransportSmallRowTable.r2.form),(94720,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-360476,TerminalTransportSmallRowTable.r6.form),(180238,TerminalTransportSmallRowTable.r7.form),(9954,TerminalTransportSmallRowTable.r8.form),(2765,TerminalTransportSmallRowTable.r9.form),(36103,TerminalTransportSmallRowTable.r10.form),(-59724,TerminalTransportSmallRowTable.r13.form),(19908,TerminalTransportSmallRowTable.r14.form),(16195,TerminalTransportSmallRowTable.r15.form),(39816,TerminalTransportSmallRowTable.r16.form),(13430,TerminalTransportSmallRowTable.r17.form),(869,TerminalTransportSmallRowTable.r18.form),(9954,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(790,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 91634754873 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,443919588526823395),(12,272848137338437794),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(20,545696274676875588),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(443919588526823395,TerminalTransportSmallRowTable.r10.form),(272848137338437794,TerminalTransportSmallRowTable.r12.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(545696274676875588,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,443919588526823395),(12,272848137338437794),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(20,545696274676875588),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(443919588526823395,TerminalTransportSmallRowTable.r10.form),(272848137338437794,TerminalTransportSmallRowTable.r12.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(545696274676875588,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,443919588526823395),(12,272848137338437794),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(20,545696274676875588),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(443919588526823395,TerminalTransportSmallRowTable.r10.form),(272848137338437794,TerminalTransportSmallRowTable.r12.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(545696274676875588,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,989615863203698983),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(24,272848137338437794),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(989615863203698983,TerminalTransportSmallRowTable.r10.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(272848137338437794,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,989615863203698983),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(24,272848137338437794),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(989615863203698983,TerminalTransportSmallRowTable.r10.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(272848137338437794,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,6275396817969539936),(1,1269892016594446836),(2,3368303853470103530),(3,5353478724720),(5,-4924259240536567806),(8,272848137338437794),(9,75791149260677165),(10,989615863203698983),(13,-1637088824030626764),(14,545696274676875588),(15,443919588526823395),(16,1091392549353751176),(17,368128439266146230),(18,23820075481927109),(24,272848137338437794),(26,1137),(30,21654614074479190)]
private def b0wq : List (ℤ × Form) := [(6275396817969539936,TerminalTransportSmallRowTable.r0.form),(1269892016594446836,TerminalTransportSmallRowTable.r1.form),(3368303853470103530,TerminalTransportSmallRowTable.r2.form),(5353478724720,TerminalTransportSmallRowTable.r3.form),(-4924259240536567806,TerminalTransportSmallRowTable.r5.form),(272848137338437794,TerminalTransportSmallRowTable.r8.form),(75791149260677165,TerminalTransportSmallRowTable.r9.form),(989615863203698983,TerminalTransportSmallRowTable.r10.form),(-1637088824030626764,TerminalTransportSmallRowTable.r13.form),(545696274676875588,TerminalTransportSmallRowTable.r14.form),(443919588526823395,TerminalTransportSmallRowTable.r15.form),(1091392549353751176,TerminalTransportSmallRowTable.r16.form),(368128439266146230,TerminalTransportSmallRowTable.r17.form),(23820075481927109,TerminalTransportSmallRowTable.r18.form),(272848137338437794,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r26.form),(21654614074479190,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 554109170803108597207 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,147973181230248780),(12,90949369926884616),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(20,181898739853769232),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(147973181230248780,TerminalTransportSmallRowTable.r10.form),(90949369926884616,TerminalTransportSmallRowTable.r12.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(181898739853769232,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,147973181230248780),(12,90949369926884616),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(20,181898739853769232),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(147973181230248780,TerminalTransportSmallRowTable.r10.form),(90949369926884616,TerminalTransportSmallRowTable.r12.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(181898739853769232,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,147973181230248780),(12,90949369926884616),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(20,181898739853769232),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(147973181230248780,TerminalTransportSmallRowTable.r10.form),(90949369926884616,TerminalTransportSmallRowTable.r12.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(181898739853769232,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,329871921084018012),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(24,90949369926884616),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(329871921084018012,TerminalTransportSmallRowTable.r10.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(90949369926884616,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,329871921084018012),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(24,90949369926884616),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(329871921084018012,TerminalTransportSmallRowTable.r10.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(90949369926884616,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,2091800393460367542),(1,423298961521116582),(2,1122834377440278860),(3,3449901954720),(5,-1641419581061393784),(8,90949369926884616),(9,25263713868579060),(10,329871921084018012),(13,-545696219561307696),(14,181898739853769232),(15,147973181230248780),(16,363797479707538464),(17,122709467361669720),(18,7940024358696276),(24,90949369926884616),(27,379),(30,7218203962451160)]
private def b0wq : List (ℤ × Form) := [(2091800393460367542,TerminalTransportSmallRowTable.r0.form),(423298961521116582,TerminalTransportSmallRowTable.r1.form),(1122834377440278860,TerminalTransportSmallRowTable.r2.form),(3449901954720,TerminalTransportSmallRowTable.r3.form),(-1641419581061393784,TerminalTransportSmallRowTable.r5.form),(90949369926884616,TerminalTransportSmallRowTable.r8.form),(25263713868579060,TerminalTransportSmallRowTable.r9.form),(329871921084018012,TerminalTransportSmallRowTable.r10.form),(-545696219561307696,TerminalTransportSmallRowTable.r13.form),(181898739853769232,TerminalTransportSmallRowTable.r14.form),(147973181230248780,TerminalTransportSmallRowTable.r15.form),(363797479707538464,TerminalTransportSmallRowTable.r16.form),(122709467361669720,TerminalTransportSmallRowTable.r17.form),(7940024358696276,TerminalTransportSmallRowTable.r18.form),(90949369926884616,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r27.form),(7218203962451160,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 196484444104653611982 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,295946392203241745),(12,181898758134675414),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(20,363797516269350828),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(295946392203241745,TerminalTransportSmallRowTable.r10.form),(181898758134675414,TerminalTransportSmallRowTable.r12.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(363797516269350828,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,295946392203241745),(12,181898758134675414),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(20,363797516269350828),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(295946392203241745,TerminalTransportSmallRowTable.r10.form),(181898758134675414,TerminalTransportSmallRowTable.r12.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(363797516269350828,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,295946392203241745),(12,181898758134675414),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(20,363797516269350828),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(295946392203241745,TerminalTransportSmallRowTable.r10.form),(181898758134675414,TerminalTransportSmallRowTable.r12.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(363797516269350828,TerminalTransportSmallRowTable.r20.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,659743908472592573),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(24,181898758134675414),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(659743908472592573,TerminalTransportSmallRowTable.r10.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(181898758134675414,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,659743908472592573),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(24,181898758134675414),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(659743908472592573,TerminalTransportSmallRowTable.r10.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(181898758134675414,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,4183597876554559374),(1,846594677306336714),(2,2245535901190625440),(3,3568985816480),(5,-3282839492049618186),(8,181898758134675414),(9,50527432815187615),(10,659743908472592573),(13,-1091392548808052484),(14,363797516269350828),(15,295946392203241745),(16,727595032538701656),(17,245418959388054130),(18,15880050313344679),(24,181898758134675414),(28,379),(30,14436409375767890)]
private def b0wq : List (ℤ × Form) := [(4183597876554559374,TerminalTransportSmallRowTable.r0.form),(846594677306336714,TerminalTransportSmallRowTable.r1.form),(2245535901190625440,TerminalTransportSmallRowTable.r2.form),(3568985816480,TerminalTransportSmallRowTable.r3.form),(-3282839492049618186,TerminalTransportSmallRowTable.r5.form),(181898758134675414,TerminalTransportSmallRowTable.r8.form),(50527432815187615,TerminalTransportSmallRowTable.r9.form),(659743908472592573,TerminalTransportSmallRowTable.r10.form),(-1091392548808052484,TerminalTransportSmallRowTable.r13.form),(363797516269350828,TerminalTransportSmallRowTable.r14.form),(295946392203241745,TerminalTransportSmallRowTable.r15.form),(727595032538701656,TerminalTransportSmallRowTable.r16.form),(245418959388054130,TerminalTransportSmallRowTable.r17.form),(15880050313344679,TerminalTransportSmallRowTable.r18.form),(181898758134675414,TerminalTransportSmallRowTable.r24.form),(379,TerminalTransportSmallRowTable.r28.form),(14436409375767890,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 369406113660443341831 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,887839086937571125),(12,545696219288458350),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(20,1091392438576916700),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(887839086937571125,TerminalTransportSmallRowTable.r10.form),(545696219288458350,TerminalTransportSmallRowTable.r12.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(1091392438576916700,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,887839086937571125),(12,545696219288458350),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(20,1091392438576916700),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(887839086937571125,TerminalTransportSmallRowTable.r10.form),(545696219288458350,TerminalTransportSmallRowTable.r12.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(1091392438576916700,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,887839086937571125),(12,545696219288458350),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(20,1091392438576916700),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(887839086937571125,TerminalTransportSmallRowTable.r10.form),(545696219288458350,TerminalTransportSmallRowTable.r12.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(1091392438576916700,TerminalTransportSmallRowTable.r20.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,1979231525514487825),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(24,545696219288458350),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(1979231525514487825,TerminalTransportSmallRowTable.r10.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(545696219288458350,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,1979231525514487825),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(24,545696219288458350),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(1979231525514487825,TerminalTransportSmallRowTable.r10.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(545696219288458350,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,12550802354486803502),(1,2539793767856815962),(2,6737006261273342420),(3,20699411728320),(5,-9848517481444081650),(8,545696219288458350),(9,151582283135682875),(10,1979231525514487825),(13,-3274177315730750100),(14,1091392438576916700),(15,887839086937571125),(16,2182784877153833400),(17,736256803801888250),(18,47640146128357475),(24,545696219288458350),(29,1137),(30,43309223753052250)]
private def b0wq : List (ℤ × Form) := [(12550802354486803502,TerminalTransportSmallRowTable.r0.form),(2539793767856815962,TerminalTransportSmallRowTable.r1.form),(6737006261273342420,TerminalTransportSmallRowTable.r2.form),(20699411728320,TerminalTransportSmallRowTable.r3.form),(-9848517481444081650,TerminalTransportSmallRowTable.r5.form),(545696219288458350,TerminalTransportSmallRowTable.r8.form),(151582283135682875,TerminalTransportSmallRowTable.r9.form),(1979231525514487825,TerminalTransportSmallRowTable.r10.form),(-3274177315730750100,TerminalTransportSmallRowTable.r13.form),(1091392438576916700,TerminalTransportSmallRowTable.r14.form),(887839086937571125,TerminalTransportSmallRowTable.r15.form),(2182784877153833400,TerminalTransportSmallRowTable.r16.form),(736256803801888250,TerminalTransportSmallRowTable.r17.form),(47640146128357475,TerminalTransportSmallRowTable.r18.form),(545696219288458350,TerminalTransportSmallRowTable.r24.form),(1137,TerminalTransportSmallRowTable.r29.form),(43309223753052250,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 1178906664003034502971 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (40659 : ℚ))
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
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433533 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((210447319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate25 (x : ℕ → ℚ) : Prop := (((215690194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(23888263069523649583652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(23888229571294894695738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(47776526115158992525270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(47776459118701482749442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalTransportSmall.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((25165824 : ℚ) + ((-(134 : ℚ)) * (x 4)) + ((-(96 : ℚ)) * (x 5)) + ((126 : ℚ) * (x 6)) + ((-(24 : ℚ)) * (x 10)) + ((-(24 : ℚ)) * (x 11)) + ((24 : ℚ) * (x 13)) + ((-(9 : ℚ)) * (x 15)) + ((-(19 : ℚ)) * (x 17)) + ((-(1 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.terminalTransportSmall.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((x 16) ≥ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.terminalTransportSmall.Holds x 31 := by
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact e30
  · exact e31
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact e30
  · exact e31
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact e30
  · exact e31
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case12.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case13.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case14.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case15.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case16.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case17.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case18.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case19.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case20.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case21.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case22.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case23.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case24.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case25.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case26.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case27.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case28.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case29.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case30.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case31.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case32.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportSmall.case33.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate22 x) : False := by
  apply BetaKernel.terminalTransportSmall.case34.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i) (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate23 x) : False := by
  apply BetaKernel.terminalTransportSmall.case35.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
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
  · exact exclude_case0 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case1 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case2 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case3 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case4 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case5 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case6 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case7 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case8 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case9 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case10 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case11 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case12 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case13 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case14 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case15 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case16 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case17 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case18 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case19 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case20 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case21 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case22 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case23 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case24 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case25 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case26 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case27 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case28 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case29 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case30 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case31 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case32 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case33 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case34 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
  · exact exclude_case35 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportSmall

end Merged_BetaKernelTerminalTransportSmallRows
