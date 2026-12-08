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
def r4 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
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
def r19 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r26 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r27 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r28 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r29 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,200),(2,5880),(4,320),(6,-1240),(7,620),(8,130),(10,50),(11,100),(12,30),(13,-180),(14,110),(15,50),(16,120),(17,25),(18,5),(19,2),(20,60),(21,25)]
private def b0wq : List (ℤ × Form) := [(200,TerminalTransportSmallRowTable.r1.form),(5880,TerminalTransportSmallRowTable.r2.form),(320,TerminalTransportSmallRowTable.r4.form),(-1240,TerminalTransportSmallRowTable.r6.form),(620,TerminalTransportSmallRowTable.r7.form),(130,TerminalTransportSmallRowTable.r8.form),(50,TerminalTransportSmallRowTable.r10.form),(100,TerminalTransportSmallRowTable.r11.form),(30,TerminalTransportSmallRowTable.r12.form),(-180,TerminalTransportSmallRowTable.r13.form),(110,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(120,TerminalTransportSmallRowTable.r16.form),(25,TerminalTransportSmallRowTable.r17.form),(5,TerminalTransportSmallRowTable.r18.form),(2,TerminalTransportSmallRowTable.r19.form),(60,TerminalTransportSmallRowTable.r20.form),(25,TerminalTransportSmallRowTable.r21.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 311100918 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,400),(2,11760),(4,640),(6,-2480),(7,1240),(8,185),(10,50),(11,200),(12,85),(13,-410),(14,220),(15,50),(16,240),(17,50),(18,10),(19,4),(20,170),(22,100)]
private def b0wq : List (ℤ × Form) := [(400,TerminalTransportSmallRowTable.r1.form),(11760,TerminalTransportSmallRowTable.r2.form),(640,TerminalTransportSmallRowTable.r4.form),(-2480,TerminalTransportSmallRowTable.r6.form),(1240,TerminalTransportSmallRowTable.r7.form),(185,TerminalTransportSmallRowTable.r8.form),(50,TerminalTransportSmallRowTable.r10.form),(200,TerminalTransportSmallRowTable.r11.form),(85,TerminalTransportSmallRowTable.r12.form),(-410,TerminalTransportSmallRowTable.r13.form),(220,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(240,TerminalTransportSmallRowTable.r16.form),(50,TerminalTransportSmallRowTable.r17.form),(10,TerminalTransportSmallRowTable.r18.form),(4,TerminalTransportSmallRowTable.r19.form),(170,TerminalTransportSmallRowTable.r20.form),(100,TerminalTransportSmallRowTable.r22.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 622201861 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,200),(2,5880),(4,320),(6,-1240),(7,620),(8,80),(10,75),(11,100),(12,30),(13,-180),(14,110),(15,50),(16,120),(17,25),(18,5),(19,2),(20,60),(23,25)]
private def b0wq : List (ℤ × Form) := [(200,TerminalTransportSmallRowTable.r1.form),(5880,TerminalTransportSmallRowTable.r2.form),(320,TerminalTransportSmallRowTable.r4.form),(-1240,TerminalTransportSmallRowTable.r6.form),(620,TerminalTransportSmallRowTable.r7.form),(80,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r10.form),(100,TerminalTransportSmallRowTable.r11.form),(30,TerminalTransportSmallRowTable.r12.form),(-180,TerminalTransportSmallRowTable.r13.form),(110,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(120,TerminalTransportSmallRowTable.r16.form),(25,TerminalTransportSmallRowTable.r17.form),(5,TerminalTransportSmallRowTable.r18.form),(2,TerminalTransportSmallRowTable.r19.form),(60,TerminalTransportSmallRowTable.r20.form),(25,TerminalTransportSmallRowTable.r23.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 311100918 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,200),(2,5880),(4,320),(6,-1240),(7,620),(8,130),(10,110),(11,100),(13,-180),(14,110),(15,50),(16,120),(17,25),(18,5),(19,2),(21,25),(24,30)]
private def b0wq : List (ℤ × Form) := [(200,TerminalTransportSmallRowTable.r1.form),(5880,TerminalTransportSmallRowTable.r2.form),(320,TerminalTransportSmallRowTable.r4.form),(-1240,TerminalTransportSmallRowTable.r6.form),(620,TerminalTransportSmallRowTable.r7.form),(130,TerminalTransportSmallRowTable.r8.form),(110,TerminalTransportSmallRowTable.r10.form),(100,TerminalTransportSmallRowTable.r11.form),(-180,TerminalTransportSmallRowTable.r13.form),(110,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(120,TerminalTransportSmallRowTable.r16.form),(25,TerminalTransportSmallRowTable.r17.form),(5,TerminalTransportSmallRowTable.r18.form),(2,TerminalTransportSmallRowTable.r19.form),(25,TerminalTransportSmallRowTable.r21.form),(30,TerminalTransportSmallRowTable.r24.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 311100918 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,400),(2,11760),(4,640),(6,-2480),(7,1240),(8,185),(10,220),(11,200),(13,-410),(14,220),(15,50),(16,240),(17,50),(18,10),(19,4),(22,100),(24,85)]
private def b0wq : List (ℤ × Form) := [(400,TerminalTransportSmallRowTable.r1.form),(11760,TerminalTransportSmallRowTable.r2.form),(640,TerminalTransportSmallRowTable.r4.form),(-2480,TerminalTransportSmallRowTable.r6.form),(1240,TerminalTransportSmallRowTable.r7.form),(185,TerminalTransportSmallRowTable.r8.form),(220,TerminalTransportSmallRowTable.r10.form),(200,TerminalTransportSmallRowTable.r11.form),(-410,TerminalTransportSmallRowTable.r13.form),(220,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(240,TerminalTransportSmallRowTable.r16.form),(50,TerminalTransportSmallRowTable.r17.form),(10,TerminalTransportSmallRowTable.r18.form),(4,TerminalTransportSmallRowTable.r19.form),(100,TerminalTransportSmallRowTable.r22.form),(85,TerminalTransportSmallRowTable.r24.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 622201861 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,200),(2,5880),(4,320),(6,-1240),(7,620),(8,80),(10,135),(11,100),(13,-180),(14,110),(15,50),(16,120),(17,25),(18,5),(19,2),(23,25),(24,30)]
private def b0wq : List (ℤ × Form) := [(200,TerminalTransportSmallRowTable.r1.form),(5880,TerminalTransportSmallRowTable.r2.form),(320,TerminalTransportSmallRowTable.r4.form),(-1240,TerminalTransportSmallRowTable.r6.form),(620,TerminalTransportSmallRowTable.r7.form),(80,TerminalTransportSmallRowTable.r8.form),(135,TerminalTransportSmallRowTable.r10.form),(100,TerminalTransportSmallRowTable.r11.form),(-180,TerminalTransportSmallRowTable.r13.form),(110,TerminalTransportSmallRowTable.r14.form),(50,TerminalTransportSmallRowTable.r15.form),(120,TerminalTransportSmallRowTable.r16.form),(25,TerminalTransportSmallRowTable.r17.form),(5,TerminalTransportSmallRowTable.r18.form),(2,TerminalTransportSmallRowTable.r19.form),(25,TerminalTransportSmallRowTable.r23.form),(30,TerminalTransportSmallRowTable.r24.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 311100918 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,3160),(2,93872),(4,5120),(5,32),(6,-19656),(7,9828),(8,2054),(10,790),(11,1580),(12,474),(13,-2844),(14,1738),(15,790),(16,1896),(17,395),(18,79),(20,948),(21,395),(25,32)]
private def b0wq : List (ℤ × Form) := [(3160,TerminalTransportSmallRowTable.r1.form),(93872,TerminalTransportSmallRowTable.r2.form),(5120,TerminalTransportSmallRowTable.r4.form),(32,TerminalTransportSmallRowTable.r5.form),(-19656,TerminalTransportSmallRowTable.r6.form),(9828,TerminalTransportSmallRowTable.r7.form),(2054,TerminalTransportSmallRowTable.r8.form),(790,TerminalTransportSmallRowTable.r10.form),(1580,TerminalTransportSmallRowTable.r11.form),(474,TerminalTransportSmallRowTable.r12.form),(-2844,TerminalTransportSmallRowTable.r13.form),(1738,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(1896,TerminalTransportSmallRowTable.r16.form),(395,TerminalTransportSmallRowTable.r17.form),(79,TerminalTransportSmallRowTable.r18.form),(948,TerminalTransportSmallRowTable.r20.form),(395,TerminalTransportSmallRowTable.r21.form),(32,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 4983967160 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,6320),(2,187744),(4,10240),(5,64),(6,-39312),(7,19656),(8,2923),(10,790),(11,3160),(12,1343),(13,-6478),(14,3476),(15,790),(16,3792),(17,790),(18,158),(20,2686),(22,1580),(25,64)]
private def b0wq : List (ℤ × Form) := [(6320,TerminalTransportSmallRowTable.r1.form),(187744,TerminalTransportSmallRowTable.r2.form),(10240,TerminalTransportSmallRowTable.r4.form),(64,TerminalTransportSmallRowTable.r5.form),(-39312,TerminalTransportSmallRowTable.r6.form),(19656,TerminalTransportSmallRowTable.r7.form),(2923,TerminalTransportSmallRowTable.r8.form),(790,TerminalTransportSmallRowTable.r10.form),(3160,TerminalTransportSmallRowTable.r11.form),(1343,TerminalTransportSmallRowTable.r12.form),(-6478,TerminalTransportSmallRowTable.r13.form),(3476,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(3792,TerminalTransportSmallRowTable.r16.form),(790,TerminalTransportSmallRowTable.r17.form),(158,TerminalTransportSmallRowTable.r18.form),(2686,TerminalTransportSmallRowTable.r20.form),(1580,TerminalTransportSmallRowTable.r22.form),(64,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 9967934715 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(1,3160),(2,93872),(4,5120),(5,32),(6,-19656),(7,9828),(8,1264),(10,1185),(11,1580),(12,474),(13,-2844),(14,1738),(15,790),(16,1896),(17,395),(18,79),(20,948),(23,395),(25,32)]
private def b0wq : List (ℤ × Form) := [(3160,TerminalTransportSmallRowTable.r1.form),(93872,TerminalTransportSmallRowTable.r2.form),(5120,TerminalTransportSmallRowTable.r4.form),(32,TerminalTransportSmallRowTable.r5.form),(-19656,TerminalTransportSmallRowTable.r6.form),(9828,TerminalTransportSmallRowTable.r7.form),(1264,TerminalTransportSmallRowTable.r8.form),(1185,TerminalTransportSmallRowTable.r10.form),(1580,TerminalTransportSmallRowTable.r11.form),(474,TerminalTransportSmallRowTable.r12.form),(-2844,TerminalTransportSmallRowTable.r13.form),(1738,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(1896,TerminalTransportSmallRowTable.r16.form),(395,TerminalTransportSmallRowTable.r17.form),(79,TerminalTransportSmallRowTable.r18.form),(948,TerminalTransportSmallRowTable.r20.form),(395,TerminalTransportSmallRowTable.r23.form),(32,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 4983967160 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(1,3160),(2,93872),(4,5120),(5,32),(6,-19656),(7,9828),(8,2054),(10,1738),(11,1580),(13,-2844),(14,1738),(15,790),(16,1896),(17,395),(18,79),(21,395),(24,474),(25,32)]
private def b0wq : List (ℤ × Form) := [(3160,TerminalTransportSmallRowTable.r1.form),(93872,TerminalTransportSmallRowTable.r2.form),(5120,TerminalTransportSmallRowTable.r4.form),(32,TerminalTransportSmallRowTable.r5.form),(-19656,TerminalTransportSmallRowTable.r6.form),(9828,TerminalTransportSmallRowTable.r7.form),(2054,TerminalTransportSmallRowTable.r8.form),(1738,TerminalTransportSmallRowTable.r10.form),(1580,TerminalTransportSmallRowTable.r11.form),(-2844,TerminalTransportSmallRowTable.r13.form),(1738,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(1896,TerminalTransportSmallRowTable.r16.form),(395,TerminalTransportSmallRowTable.r17.form),(79,TerminalTransportSmallRowTable.r18.form),(395,TerminalTransportSmallRowTable.r21.form),(474,TerminalTransportSmallRowTable.r24.form),(32,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 4983967160 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(1,6320),(2,187744),(4,10240),(5,64),(6,-39312),(7,19656),(8,2923),(10,3476),(11,3160),(13,-6478),(14,3476),(15,790),(16,3792),(17,790),(18,158),(22,1580),(24,1343),(25,64)]
private def b0wq : List (ℤ × Form) := [(6320,TerminalTransportSmallRowTable.r1.form),(187744,TerminalTransportSmallRowTable.r2.form),(10240,TerminalTransportSmallRowTable.r4.form),(64,TerminalTransportSmallRowTable.r5.form),(-39312,TerminalTransportSmallRowTable.r6.form),(19656,TerminalTransportSmallRowTable.r7.form),(2923,TerminalTransportSmallRowTable.r8.form),(3476,TerminalTransportSmallRowTable.r10.form),(3160,TerminalTransportSmallRowTable.r11.form),(-6478,TerminalTransportSmallRowTable.r13.form),(3476,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(3792,TerminalTransportSmallRowTable.r16.form),(790,TerminalTransportSmallRowTable.r17.form),(158,TerminalTransportSmallRowTable.r18.form),(1580,TerminalTransportSmallRowTable.r22.form),(1343,TerminalTransportSmallRowTable.r24.form),(64,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 9967934715 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(1,3160),(2,93872),(4,5120),(5,32),(6,-19656),(7,9828),(8,1264),(10,2133),(11,1580),(13,-2844),(14,1738),(15,790),(16,1896),(17,395),(18,79),(23,395),(24,474),(25,32)]
private def b0wq : List (ℤ × Form) := [(3160,TerminalTransportSmallRowTable.r1.form),(93872,TerminalTransportSmallRowTable.r2.form),(5120,TerminalTransportSmallRowTable.r4.form),(32,TerminalTransportSmallRowTable.r5.form),(-19656,TerminalTransportSmallRowTable.r6.form),(9828,TerminalTransportSmallRowTable.r7.form),(1264,TerminalTransportSmallRowTable.r8.form),(2133,TerminalTransportSmallRowTable.r10.form),(1580,TerminalTransportSmallRowTable.r11.form),(-2844,TerminalTransportSmallRowTable.r13.form),(1738,TerminalTransportSmallRowTable.r14.form),(790,TerminalTransportSmallRowTable.r15.form),(1896,TerminalTransportSmallRowTable.r16.form),(395,TerminalTransportSmallRowTable.r17.form),(79,TerminalTransportSmallRowTable.r18.form),(395,TerminalTransportSmallRowTable.r23.form),(474,TerminalTransportSmallRowTable.r24.form),(32,TerminalTransportSmallRowTable.r25.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 4983967160 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,340975116458526656),(1,57819293389769736),(2,215134794517314020),(3,291922322720),(5,-268517214523541956),(8,56301996593645894),(10,21654614074479190),(11,43309228148958380),(12,12992768444687514),(13,-77956610668125084),(14,47640150963854218),(15,21654614074479190),(16,51971073778750056),(17,10827307037239595),(18,2165461407447919),(20,25985536889375028),(21,10827307037239595),(26,62)]
private def b0wq : List (ℤ × Form) := [(340975116458526656,TerminalTransportSmallRowTable.r0.form),(57819293389769736,TerminalTransportSmallRowTable.r1.form),(215134794517314020,TerminalTransportSmallRowTable.r2.form),(291922322720,TerminalTransportSmallRowTable.r3.form),(-268517214523541956,TerminalTransportSmallRowTable.r5.form),(56301996593645894,TerminalTransportSmallRowTable.r8.form),(21654614074479190,TerminalTransportSmallRowTable.r10.form),(43309228148958380,TerminalTransportSmallRowTable.r11.form),(12992768444687514,TerminalTransportSmallRowTable.r12.form),(-77956610668125084,TerminalTransportSmallRowTable.r13.form),(47640150963854218,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(51971073778750056,TerminalTransportSmallRowTable.r16.form),(10827307037239595,TerminalTransportSmallRowTable.r17.form),(2165461407447919,TerminalTransportSmallRowTable.r18.form),(25985536889375028,TerminalTransportSmallRowTable.r20.form),(10827307037239595,TerminalTransportSmallRowTable.r21.form),(62,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 30751828302302958912 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,681950232917053312),(1,115638586779539472),(2,430269589034628040),(3,583844645440),(5,-537034429047083912),(8,80122072075573003),(10,21654614074479190),(11,86618456297916760),(12,36812843926614623),(13,-177567835410729358),(14,95280301927708436),(15,21654614074479190),(16,103942147557500112),(17,21654614074479190),(18,4330922814895838),(20,73625687853229246),(22,43309228148958380),(26,124)]
private def b0wq : List (ℤ × Form) := [(681950232917053312,TerminalTransportSmallRowTable.r0.form),(115638586779539472,TerminalTransportSmallRowTable.r1.form),(430269589034628040,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034429047083912,TerminalTransportSmallRowTable.r5.form),(80122072075573003,TerminalTransportSmallRowTable.r8.form),(21654614074479190,TerminalTransportSmallRowTable.r10.form),(86618456297916760,TerminalTransportSmallRowTable.r11.form),(36812843926614623,TerminalTransportSmallRowTable.r12.form),(-177567835410729358,TerminalTransportSmallRowTable.r13.form),(95280301927708436,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(103942147557500112,TerminalTransportSmallRowTable.r16.form),(21654614074479190,TerminalTransportSmallRowTable.r17.form),(4330922814895838,TerminalTransportSmallRowTable.r18.form),(73625687853229246,TerminalTransportSmallRowTable.r20.form),(43309228148958380,TerminalTransportSmallRowTable.r22.form),(124,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 61514483911643157419 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,340975116458526656),(1,57819293389769736),(2,215134794517314020),(3,291922322720),(5,-268517214523541956),(8,34647382519166704),(10,32481921111718785),(11,43309228148958380),(12,12992768444687514),(13,-77956610668125084),(14,47640150963854218),(15,21654614074479190),(16,51971073778750056),(17,10827307037239595),(18,2165461407447919),(20,25985536889375028),(23,10827307037239595),(26,62)]
private def b0wq : List (ℤ × Form) := [(340975116458526656,TerminalTransportSmallRowTable.r0.form),(57819293389769736,TerminalTransportSmallRowTable.r1.form),(215134794517314020,TerminalTransportSmallRowTable.r2.form),(291922322720,TerminalTransportSmallRowTable.r3.form),(-268517214523541956,TerminalTransportSmallRowTable.r5.form),(34647382519166704,TerminalTransportSmallRowTable.r8.form),(32481921111718785,TerminalTransportSmallRowTable.r10.form),(43309228148958380,TerminalTransportSmallRowTable.r11.form),(12992768444687514,TerminalTransportSmallRowTable.r12.form),(-77956610668125084,TerminalTransportSmallRowTable.r13.form),(47640150963854218,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(51971073778750056,TerminalTransportSmallRowTable.r16.form),(10827307037239595,TerminalTransportSmallRowTable.r17.form),(2165461407447919,TerminalTransportSmallRowTable.r18.form),(25985536889375028,TerminalTransportSmallRowTable.r20.form),(10827307037239595,TerminalTransportSmallRowTable.r23.form),(62,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 30751828302302958912 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,340975116458526656),(1,57819293389769736),(2,215134794517314020),(3,291922322720),(5,-268517214523541956),(8,56301996593645894),(10,47640150963854218),(11,43309228148958380),(13,-77956610668125084),(14,47640150963854218),(15,21654614074479190),(16,51971073778750056),(17,10827307037239595),(18,2165461407447919),(21,10827307037239595),(24,12992768444687514),(26,62)]
private def b0wq : List (ℤ × Form) := [(340975116458526656,TerminalTransportSmallRowTable.r0.form),(57819293389769736,TerminalTransportSmallRowTable.r1.form),(215134794517314020,TerminalTransportSmallRowTable.r2.form),(291922322720,TerminalTransportSmallRowTable.r3.form),(-268517214523541956,TerminalTransportSmallRowTable.r5.form),(56301996593645894,TerminalTransportSmallRowTable.r8.form),(47640150963854218,TerminalTransportSmallRowTable.r10.form),(43309228148958380,TerminalTransportSmallRowTable.r11.form),(-77956610668125084,TerminalTransportSmallRowTable.r13.form),(47640150963854218,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(51971073778750056,TerminalTransportSmallRowTable.r16.form),(10827307037239595,TerminalTransportSmallRowTable.r17.form),(2165461407447919,TerminalTransportSmallRowTable.r18.form),(10827307037239595,TerminalTransportSmallRowTable.r21.form),(12992768444687514,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 30751828302302958912 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,681950232917053312),(1,115638586779539472),(2,430269589034628040),(3,583844645440),(5,-537034429047083912),(8,80122072075573003),(10,95280301927708436),(11,86618456297916760),(13,-177567835410729358),(14,95280301927708436),(15,21654614074479190),(16,103942147557500112),(17,21654614074479190),(18,4330922814895838),(22,43309228148958380),(24,36812843926614623),(26,124)]
private def b0wq : List (ℤ × Form) := [(681950232917053312,TerminalTransportSmallRowTable.r0.form),(115638586779539472,TerminalTransportSmallRowTable.r1.form),(430269589034628040,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034429047083912,TerminalTransportSmallRowTable.r5.form),(80122072075573003,TerminalTransportSmallRowTable.r8.form),(95280301927708436,TerminalTransportSmallRowTable.r10.form),(86618456297916760,TerminalTransportSmallRowTable.r11.form),(-177567835410729358,TerminalTransportSmallRowTable.r13.form),(95280301927708436,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(103942147557500112,TerminalTransportSmallRowTable.r16.form),(21654614074479190,TerminalTransportSmallRowTable.r17.form),(4330922814895838,TerminalTransportSmallRowTable.r18.form),(43309228148958380,TerminalTransportSmallRowTable.r22.form),(36812843926614623,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 61514483911643157419 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,340975116458526656),(1,57819293389769736),(2,215134794517314020),(3,291922322720),(5,-268517214523541956),(8,34647382519166704),(10,58467458001093813),(11,43309228148958380),(13,-77956610668125084),(14,47640150963854218),(15,21654614074479190),(16,51971073778750056),(17,10827307037239595),(18,2165461407447919),(23,10827307037239595),(24,12992768444687514),(26,62)]
private def b0wq : List (ℤ × Form) := [(340975116458526656,TerminalTransportSmallRowTable.r0.form),(57819293389769736,TerminalTransportSmallRowTable.r1.form),(215134794517314020,TerminalTransportSmallRowTable.r2.form),(291922322720,TerminalTransportSmallRowTable.r3.form),(-268517214523541956,TerminalTransportSmallRowTable.r5.form),(34647382519166704,TerminalTransportSmallRowTable.r8.form),(58467458001093813,TerminalTransportSmallRowTable.r10.form),(43309228148958380,TerminalTransportSmallRowTable.r11.form),(-77956610668125084,TerminalTransportSmallRowTable.r13.form),(47640150963854218,TerminalTransportSmallRowTable.r14.form),(21654614074479190,TerminalTransportSmallRowTable.r15.form),(51971073778750056,TerminalTransportSmallRowTable.r16.form),(10827307037239595,TerminalTransportSmallRowTable.r17.form),(2165461407447919,TerminalTransportSmallRowTable.r18.form),(10827307037239595,TerminalTransportSmallRowTable.r23.form),(12992768444687514,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r26.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 30751828302302958912 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,28150995453559524),(10,10827305943676740),(11,21654611887353480),(12,6496383566206044),(13,-38978301397236264),(14,23820073076088828),(15,10827305943676740),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(20,12992767132412088),(21,5413652971838370),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(28150995453559524,TerminalTransportSmallRowTable.r8.form),(10827305943676740,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(6496383566206044,TerminalTransportSmallRowTable.r12.form),(-38978301397236264,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(10827305943676740,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(12992767132412088,TerminalTransportSmallRowTable.r20.form),(5413652971838370,TerminalTransportSmallRowTable.r21.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 16352694639043961178 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,20030515995801969),(10,5413652971838370),(11,21654611887353480),(12,9203210052125229),(13,-44391954369074634),(14,23820073076088828),(15,5413652971838370),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(20,18406420104250458),(22,10827305943676740),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(20030515995801969,TerminalTransportSmallRowTable.r8.form),(5413652971838370,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(9203210052125229,TerminalTransportSmallRowTable.r12.form),(-44391954369074634,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(5413652971838370,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(18406420104250458,TerminalTransportSmallRowTable.r20.form),(10827305943676740,TerminalTransportSmallRowTable.r22.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 16355401465529880363 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,17323689509882784),(10,16240958915515110),(11,21654611887353480),(12,6496383566206044),(13,-38978301397236264),(14,23820073076088828),(15,10827305943676740),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(20,12992767132412088),(23,5413652971838370),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(17323689509882784,TerminalTransportSmallRowTable.r8.form),(16240958915515110,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(6496383566206044,TerminalTransportSmallRowTable.r12.form),(-38978301397236264,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(10827305943676740,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(12992767132412088,TerminalTransportSmallRowTable.r20.form),(5413652971838370,TerminalTransportSmallRowTable.r23.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 16352694639043961178 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,28150995453559524),(10,23820073076088828),(11,21654611887353480),(13,-38978301397236264),(14,23820073076088828),(15,10827305943676740),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(21,5413652971838370),(24,6496383566206044),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(28150995453559524,TerminalTransportSmallRowTable.r8.form),(23820073076088828,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(-38978301397236264,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(10827305943676740,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(5413652971838370,TerminalTransportSmallRowTable.r21.form),(6496383566206044,TerminalTransportSmallRowTable.r24.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 16352694639043961178 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,20030515995801969),(10,23820073076088828),(11,21654611887353480),(13,-44391954369074634),(14,23820073076088828),(15,5413652971838370),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(22,10827305943676740),(24,9203210052125229),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(20030515995801969,TerminalTransportSmallRowTable.r8.form),(23820073076088828,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(-44391954369074634,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(5413652971838370,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(10827305943676740,TerminalTransportSmallRowTable.r22.form),(9203210052125229,TerminalTransportSmallRowTable.r24.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 16355401465529880363 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,170487677230799358),(1,28909779995829198),(2,107572828954177580),(3,282181954080),(5,-134258593701591576),(8,17323689509882784),(10,29233726047927198),(11,21654611887353480),(13,-38978301397236264),(14,23820073076088828),(15,10827305943676740),(16,25985534264824176),(17,5413652971838370),(18,1082730594367674),(23,5413652971838370),(24,6496383566206044),(27,31)]
private def b0wq : List (ℤ × Form) := [(170487677230799358,TerminalTransportSmallRowTable.r0.form),(28909779995829198,TerminalTransportSmallRowTable.r1.form),(107572828954177580,TerminalTransportSmallRowTable.r2.form),(282181954080,TerminalTransportSmallRowTable.r3.form),(-134258593701591576,TerminalTransportSmallRowTable.r5.form),(17323689509882784,TerminalTransportSmallRowTable.r8.form),(29233726047927198,TerminalTransportSmallRowTable.r10.form),(21654611887353480,TerminalTransportSmallRowTable.r11.form),(-38978301397236264,TerminalTransportSmallRowTable.r13.form),(23820073076088828,TerminalTransportSmallRowTable.r14.form),(10827305943676740,TerminalTransportSmallRowTable.r15.form),(25985534264824176,TerminalTransportSmallRowTable.r16.form),(5413652971838370,TerminalTransportSmallRowTable.r17.form),(1082730594367674,TerminalTransportSmallRowTable.r18.form),(5413652971838370,TerminalTransportSmallRowTable.r23.form),(6496383566206044,TerminalTransportSmallRowTable.r24.form),(31,TerminalTransportSmallRowTable.r27.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 16352694639043961178 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,681950232576077932),(1,115638586721720692),(2,430269588819491640),(3,583844645440),(5,-537034428778565508),(8,112603993130989542),(10,43309228127303670),(11,86618456254607340),(12,25985536876382202),(13,-155913221258293212),(14,95280301880068074),(15,43309228127303670),(16,103942147505528808),(17,21654614063651835),(18,4330922812730367),(20,51971073752764404),(21,21654614063651835),(28,62)]
private def b0wq : List (ℤ × Form) := [(681950232576077932,TerminalTransportSmallRowTable.r0.form),(115638586721720692,TerminalTransportSmallRowTable.r1.form),(430269588819491640,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034428778565508,TerminalTransportSmallRowTable.r5.form),(112603993130989542,TerminalTransportSmallRowTable.r8.form),(43309228127303670,TerminalTransportSmallRowTable.r10.form),(86618456254607340,TerminalTransportSmallRowTable.r11.form),(25985536876382202,TerminalTransportSmallRowTable.r12.form),(-155913221258293212,TerminalTransportSmallRowTable.r13.form),(95280301880068074,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(103942147505528808,TerminalTransportSmallRowTable.r16.form),(21654614063651835,TerminalTransportSmallRowTable.r17.form),(4330922812730367,TerminalTransportSmallRowTable.r18.form),(51971073752764404,TerminalTransportSmallRowTable.r20.form),(21654614063651835,TerminalTransportSmallRowTable.r21.form),(62,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 61503656569995187108 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,1363900465152155864),(1,231277173443441384),(2,860539177638983280),(3,1167689290880),(5,-1074068857557131016),(8,160244144071023579),(10,43309228127303670),(11,173236912509214680),(12,73625687816416239),(13,-355135670643890094),(14,190560603760136148),(15,43309228127303670),(16,207884295011057616),(17,43309228127303670),(18,8661845625460734),(20,147251375632832478),(22,86618456254607340),(28,124)]
private def b0wq : List (ℤ × Form) := [(1363900465152155864,TerminalTransportSmallRowTable.r0.form),(231277173443441384,TerminalTransportSmallRowTable.r1.form),(860539177638983280,TerminalTransportSmallRowTable.r2.form),(1167689290880,TerminalTransportSmallRowTable.r3.form),(-1074068857557131016,TerminalTransportSmallRowTable.r5.form),(160244144071023579,TerminalTransportSmallRowTable.r8.form),(43309228127303670,TerminalTransportSmallRowTable.r10.form),(173236912509214680,TerminalTransportSmallRowTable.r11.form),(73625687816416239,TerminalTransportSmallRowTable.r12.form),(-355135670643890094,TerminalTransportSmallRowTable.r13.form),(190560603760136148,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(207884295011057616,TerminalTransportSmallRowTable.r16.form),(43309228127303670,TerminalTransportSmallRowTable.r17.form),(8661845625460734,TerminalTransportSmallRowTable.r18.form),(147251375632832478,TerminalTransportSmallRowTable.r20.form),(86618456254607340,TerminalTransportSmallRowTable.r22.form),(124,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 123028967754054026051 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,681950232576077932),(1,115638586721720692),(2,430269588819491640),(3,583844645440),(5,-537034428778565508),(8,69294765003685872),(10,64963842190955505),(11,86618456254607340),(12,25985536876382202),(13,-155913221258293212),(14,95280301880068074),(15,43309228127303670),(16,103942147505528808),(17,21654614063651835),(18,4330922812730367),(20,51971073752764404),(23,21654614063651835),(28,62)]
private def b0wq : List (ℤ × Form) := [(681950232576077932,TerminalTransportSmallRowTable.r0.form),(115638586721720692,TerminalTransportSmallRowTable.r1.form),(430269588819491640,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034428778565508,TerminalTransportSmallRowTable.r5.form),(69294765003685872,TerminalTransportSmallRowTable.r8.form),(64963842190955505,TerminalTransportSmallRowTable.r10.form),(86618456254607340,TerminalTransportSmallRowTable.r11.form),(25985536876382202,TerminalTransportSmallRowTable.r12.form),(-155913221258293212,TerminalTransportSmallRowTable.r13.form),(95280301880068074,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(103942147505528808,TerminalTransportSmallRowTable.r16.form),(21654614063651835,TerminalTransportSmallRowTable.r17.form),(4330922812730367,TerminalTransportSmallRowTable.r18.form),(51971073752764404,TerminalTransportSmallRowTable.r20.form),(21654614063651835,TerminalTransportSmallRowTable.r23.form),(62,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 61503656569995187108 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,681950232576077932),(1,115638586721720692),(2,430269588819491640),(3,583844645440),(5,-537034428778565508),(8,112603993130989542),(10,95280301880068074),(11,86618456254607340),(13,-155913221258293212),(14,95280301880068074),(15,43309228127303670),(16,103942147505528808),(17,21654614063651835),(18,4330922812730367),(21,21654614063651835),(24,25985536876382202),(28,62)]
private def b0wq : List (ℤ × Form) := [(681950232576077932,TerminalTransportSmallRowTable.r0.form),(115638586721720692,TerminalTransportSmallRowTable.r1.form),(430269588819491640,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034428778565508,TerminalTransportSmallRowTable.r5.form),(112603993130989542,TerminalTransportSmallRowTable.r8.form),(95280301880068074,TerminalTransportSmallRowTable.r10.form),(86618456254607340,TerminalTransportSmallRowTable.r11.form),(-155913221258293212,TerminalTransportSmallRowTable.r13.form),(95280301880068074,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(103942147505528808,TerminalTransportSmallRowTable.r16.form),(21654614063651835,TerminalTransportSmallRowTable.r17.form),(4330922812730367,TerminalTransportSmallRowTable.r18.form),(21654614063651835,TerminalTransportSmallRowTable.r21.form),(25985536876382202,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 61503656569995187108 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,1363900465152155864),(1,231277173443441384),(2,860539177638983280),(3,1167689290880),(5,-1074068857557131016),(8,160244144071023579),(10,190560603760136148),(11,173236912509214680),(13,-355135670643890094),(14,190560603760136148),(15,43309228127303670),(16,207884295011057616),(17,43309228127303670),(18,8661845625460734),(22,86618456254607340),(24,73625687816416239),(28,124)]
private def b0wq : List (ℤ × Form) := [(1363900465152155864,TerminalTransportSmallRowTable.r0.form),(231277173443441384,TerminalTransportSmallRowTable.r1.form),(860539177638983280,TerminalTransportSmallRowTable.r2.form),(1167689290880,TerminalTransportSmallRowTable.r3.form),(-1074068857557131016,TerminalTransportSmallRowTable.r5.form),(160244144071023579,TerminalTransportSmallRowTable.r8.form),(190560603760136148,TerminalTransportSmallRowTable.r10.form),(173236912509214680,TerminalTransportSmallRowTable.r11.form),(-355135670643890094,TerminalTransportSmallRowTable.r13.form),(190560603760136148,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(207884295011057616,TerminalTransportSmallRowTable.r16.form),(43309228127303670,TerminalTransportSmallRowTable.r17.form),(8661845625460734,TerminalTransportSmallRowTable.r18.form),(86618456254607340,TerminalTransportSmallRowTable.r22.form),(73625687816416239,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 123028967754054026051 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,681950232576077932),(1,115638586721720692),(2,430269588819491640),(3,583844645440),(5,-537034428778565508),(8,69294765003685872),(10,116934915943719909),(11,86618456254607340),(13,-155913221258293212),(14,95280301880068074),(15,43309228127303670),(16,103942147505528808),(17,21654614063651835),(18,4330922812730367),(23,21654614063651835),(24,25985536876382202),(28,62)]
private def b0wq : List (ℤ × Form) := [(681950232576077932,TerminalTransportSmallRowTable.r0.form),(115638586721720692,TerminalTransportSmallRowTable.r1.form),(430269588819491640,TerminalTransportSmallRowTable.r2.form),(583844645440,TerminalTransportSmallRowTable.r3.form),(-537034428778565508,TerminalTransportSmallRowTable.r5.form),(69294765003685872,TerminalTransportSmallRowTable.r8.form),(116934915943719909,TerminalTransportSmallRowTable.r10.form),(86618456254607340,TerminalTransportSmallRowTable.r11.form),(-155913221258293212,TerminalTransportSmallRowTable.r13.form),(95280301880068074,TerminalTransportSmallRowTable.r14.form),(43309228127303670,TerminalTransportSmallRowTable.r15.form),(103942147505528808,TerminalTransportSmallRowTable.r16.form),(21654614063651835,TerminalTransportSmallRowTable.r17.form),(4330922812730367,TerminalTransportSmallRowTable.r18.form),(21654614063651835,TerminalTransportSmallRowTable.r23.form),(25985536876382202,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r28.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 61503656569995187108 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,681950708582222052),(1,115639119925498012),(2,430291315601573920),(3,1128727816320),(5,-537034374537847900),(8,112603981757935850),(10,43309223753052250),(11,86618447506104500),(12,25985534251831350),(13,-155913205510988100),(14,95280292256714950),(15,43309223753052250),(16,103942137007325400),(17,21654611876526125),(18,4330922375305225),(20,51971068503662700),(21,21654611876526125),(29,62)]
private def b0wq : List (ℤ × Form) := [(681950708582222052,TerminalTransportSmallRowTable.r0.form),(115639119925498012,TerminalTransportSmallRowTable.r1.form),(430291315601573920,TerminalTransportSmallRowTable.r2.form),(1128727816320,TerminalTransportSmallRowTable.r3.form),(-537034374537847900,TerminalTransportSmallRowTable.r5.form),(112603981757935850,TerminalTransportSmallRowTable.r8.form),(43309223753052250,TerminalTransportSmallRowTable.r10.form),(86618447506104500,TerminalTransportSmallRowTable.r11.form),(25985534251831350,TerminalTransportSmallRowTable.r12.form),(-155913205510988100,TerminalTransportSmallRowTable.r13.form),(95280292256714950,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(103942137007325400,TerminalTransportSmallRowTable.r16.form),(21654611876526125,TerminalTransportSmallRowTable.r17.form),(4330922375305225,TerminalTransportSmallRowTable.r18.form),(51971068503662700,TerminalTransportSmallRowTable.r20.form),(21654611876526125,TerminalTransportSmallRowTable.r21.form),(62,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 65410778521565113996 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,1363901417164444104),(1,231278239850996024),(2,860582631203147840),(3,2257455632640),(5,-1074068749075695800),(8,160244127886293325),(10,43309223753052250),(11,173236895012209000),(12,73625680380188825),(13,-355135634775028450),(14,190560584513429900),(15,43309223753052250),(16,207884274014650800),(17,43309223753052250),(18,8661844750610450),(20,147251360760377650),(22,86618447506104500),(29,124)]
private def b0wq : List (ℤ × Form) := [(1363901417164444104,TerminalTransportSmallRowTable.r0.form),(231278239850996024,TerminalTransportSmallRowTable.r1.form),(860582631203147840,TerminalTransportSmallRowTable.r2.form),(2257455632640,TerminalTransportSmallRowTable.r3.form),(-1074068749075695800,TerminalTransportSmallRowTable.r5.form),(160244127886293325,TerminalTransportSmallRowTable.r8.form),(43309223753052250,TerminalTransportSmallRowTable.r10.form),(173236895012209000,TerminalTransportSmallRowTable.r11.form),(73625680380188825,TerminalTransportSmallRowTable.r12.form),(-355135634775028450,TerminalTransportSmallRowTable.r13.form),(190560584513429900,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(207884274014650800,TerminalTransportSmallRowTable.r16.form),(43309223753052250,TerminalTransportSmallRowTable.r17.form),(8661844750610450,TerminalTransportSmallRowTable.r18.form),(147251360760377650,TerminalTransportSmallRowTable.r20.form),(86618447506104500,TerminalTransportSmallRowTable.r22.form),(124,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 130843211655006754117 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,681950708582222052),(1,115639119925498012),(2,430291315601573920),(3,1128727816320),(5,-537034374537847900),(8,69294758004883600),(10,64963835629578375),(11,86618447506104500),(12,25985534251831350),(13,-155913205510988100),(14,95280292256714950),(15,43309223753052250),(16,103942137007325400),(17,21654611876526125),(18,4330922375305225),(20,51971068503662700),(23,21654611876526125),(29,62)]
private def b0wq : List (ℤ × Form) := [(681950708582222052,TerminalTransportSmallRowTable.r0.form),(115639119925498012,TerminalTransportSmallRowTable.r1.form),(430291315601573920,TerminalTransportSmallRowTable.r2.form),(1128727816320,TerminalTransportSmallRowTable.r3.form),(-537034374537847900,TerminalTransportSmallRowTable.r5.form),(69294758004883600,TerminalTransportSmallRowTable.r8.form),(64963835629578375,TerminalTransportSmallRowTable.r10.form),(86618447506104500,TerminalTransportSmallRowTable.r11.form),(25985534251831350,TerminalTransportSmallRowTable.r12.form),(-155913205510988100,TerminalTransportSmallRowTable.r13.form),(95280292256714950,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(103942137007325400,TerminalTransportSmallRowTable.r16.form),(21654611876526125,TerminalTransportSmallRowTable.r17.form),(4330922375305225,TerminalTransportSmallRowTable.r18.form),(51971068503662700,TerminalTransportSmallRowTable.r20.form),(21654611876526125,TerminalTransportSmallRowTable.r23.form),(62,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 65410778521565113996 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,681950708582222052),(1,115639119925498012),(2,430291315601573920),(3,1128727816320),(5,-537034374537847900),(8,112603981757935850),(10,95280292256714950),(11,86618447506104500),(13,-155913205510988100),(14,95280292256714950),(15,43309223753052250),(16,103942137007325400),(17,21654611876526125),(18,4330922375305225),(21,21654611876526125),(24,25985534251831350),(29,62)]
private def b0wq : List (ℤ × Form) := [(681950708582222052,TerminalTransportSmallRowTable.r0.form),(115639119925498012,TerminalTransportSmallRowTable.r1.form),(430291315601573920,TerminalTransportSmallRowTable.r2.form),(1128727816320,TerminalTransportSmallRowTable.r3.form),(-537034374537847900,TerminalTransportSmallRowTable.r5.form),(112603981757935850,TerminalTransportSmallRowTable.r8.form),(95280292256714950,TerminalTransportSmallRowTable.r10.form),(86618447506104500,TerminalTransportSmallRowTable.r11.form),(-155913205510988100,TerminalTransportSmallRowTable.r13.form),(95280292256714950,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(103942137007325400,TerminalTransportSmallRowTable.r16.form),(21654611876526125,TerminalTransportSmallRowTable.r17.form),(4330922375305225,TerminalTransportSmallRowTable.r18.form),(21654611876526125,TerminalTransportSmallRowTable.r21.form),(25985534251831350,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 65410778521565113996 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,1363901417164444104),(1,231278239850996024),(2,860582631203147840),(3,2257455632640),(5,-1074068749075695800),(8,160244127886293325),(10,190560584513429900),(11,173236895012209000),(13,-355135634775028450),(14,190560584513429900),(15,43309223753052250),(16,207884274014650800),(17,43309223753052250),(18,8661844750610450),(22,86618447506104500),(24,73625680380188825),(29,124)]
private def b0wq : List (ℤ × Form) := [(1363901417164444104,TerminalTransportSmallRowTable.r0.form),(231278239850996024,TerminalTransportSmallRowTable.r1.form),(860582631203147840,TerminalTransportSmallRowTable.r2.form),(2257455632640,TerminalTransportSmallRowTable.r3.form),(-1074068749075695800,TerminalTransportSmallRowTable.r5.form),(160244127886293325,TerminalTransportSmallRowTable.r8.form),(190560584513429900,TerminalTransportSmallRowTable.r10.form),(173236895012209000,TerminalTransportSmallRowTable.r11.form),(-355135634775028450,TerminalTransportSmallRowTable.r13.form),(190560584513429900,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(207884274014650800,TerminalTransportSmallRowTable.r16.form),(43309223753052250,TerminalTransportSmallRowTable.r17.form),(8661844750610450,TerminalTransportSmallRowTable.r18.form),(86618447506104500,TerminalTransportSmallRowTable.r22.form),(73625680380188825,TerminalTransportSmallRowTable.r24.form),(124,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 130843211655006754117 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,681950708582222052),(1,115639119925498012),(2,430291315601573920),(3,1128727816320),(5,-537034374537847900),(8,69294758004883600),(10,116934904133241075),(11,86618447506104500),(13,-155913205510988100),(14,95280292256714950),(15,43309223753052250),(16,103942137007325400),(17,21654611876526125),(18,4330922375305225),(23,21654611876526125),(24,25985534251831350),(29,62)]
private def b0wq : List (ℤ × Form) := [(681950708582222052,TerminalTransportSmallRowTable.r0.form),(115639119925498012,TerminalTransportSmallRowTable.r1.form),(430291315601573920,TerminalTransportSmallRowTable.r2.form),(1128727816320,TerminalTransportSmallRowTable.r3.form),(-537034374537847900,TerminalTransportSmallRowTable.r5.form),(69294758004883600,TerminalTransportSmallRowTable.r8.form),(116934904133241075,TerminalTransportSmallRowTable.r10.form),(86618447506104500,TerminalTransportSmallRowTable.r11.form),(-155913205510988100,TerminalTransportSmallRowTable.r13.form),(95280292256714950,TerminalTransportSmallRowTable.r14.form),(43309223753052250,TerminalTransportSmallRowTable.r15.form),(103942137007325400,TerminalTransportSmallRowTable.r16.form),(21654611876526125,TerminalTransportSmallRowTable.r17.form),(4330922375305225,TerminalTransportSmallRowTable.r18.form),(21654611876526125,TerminalTransportSmallRowTable.r23.form),(25985534251831350,TerminalTransportSmallRowTable.r24.form),(62,TerminalTransportSmallRowTable.r29.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 65410778521565113996 x hx h (by decide)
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate25 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
