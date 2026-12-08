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
def r18 : Row := ⟨(n 24117248 (n 0 (n 0 (n 16 z z) (n (-16) (n (-31) z z) z)) (n (-112) (n 0 (n (-24) z z) z) (n 16 z z))) (n 0 (n (-112) z z) (n 112 (n (-24) (n 7 z z) z) z))), .le⟩
def r19 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 z z)) (n 0 (n 0 (n 4 z z) z) (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r23 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r24 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r25 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r26 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,5160),(4,240),(6,-880),(7,440),(8,60),(10,100),(11,40),(12,20),(13,-120),(14,155),(15,100),(16,80),(17,20),(18,5),(19,2),(20,40)]
private def b0wq : List (ℤ × Form) := [(5160,TerminalTransportLogRowTable.r2.form),(240,TerminalTransportLogRowTable.r4.form),(-880,TerminalTransportLogRowTable.r6.form),(440,TerminalTransportLogRowTable.r7.form),(60,TerminalTransportLogRowTable.r8.form),(100,TerminalTransportLogRowTable.r10.form),(40,TerminalTransportLogRowTable.r11.form),(20,TerminalTransportLogRowTable.r12.form),(-120,TerminalTransportLogRowTable.r13.form),(155,TerminalTransportLogRowTable.r14.form),(100,TerminalTransportLogRowTable.r15.form),(80,TerminalTransportLogRowTable.r16.form),(20,TerminalTransportLogRowTable.r17.form),(5,TerminalTransportLogRowTable.r18.form),(2,TerminalTransportLogRowTable.r19.form),(40,TerminalTransportLogRowTable.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 344633678 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,5160),(4,240),(6,-880),(7,440),(8,60),(9,40),(10,100),(11,40),(13,-120),(14,155),(15,100),(16,80),(17,20),(18,5),(19,2),(21,20)]
private def b0wq : List (ℤ × Form) := [(5160,TerminalTransportLogRowTable.r2.form),(240,TerminalTransportLogRowTable.r4.form),(-880,TerminalTransportLogRowTable.r6.form),(440,TerminalTransportLogRowTable.r7.form),(60,TerminalTransportLogRowTable.r8.form),(40,TerminalTransportLogRowTable.r9.form),(100,TerminalTransportLogRowTable.r10.form),(40,TerminalTransportLogRowTable.r11.form),(-120,TerminalTransportLogRowTable.r13.form),(155,TerminalTransportLogRowTable.r14.form),(100,TerminalTransportLogRowTable.r15.form),(80,TerminalTransportLogRowTable.r16.form),(20,TerminalTransportLogRowTable.r17.form),(5,TerminalTransportLogRowTable.r18.form),(2,TerminalTransportLogRowTable.r19.form),(20,TerminalTransportLogRowTable.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 344633678 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,82496),(4,3856),(5,32),(6,-13968),(7,6984),(8,948),(10,1580),(11,632),(12,316),(13,-1896),(14,2449),(15,1580),(16,1264),(17,316),(18,79),(20,632),(22,32)]
private def b0wq : List (ℤ × Form) := [(82496,TerminalTransportLogRowTable.r2.form),(3856,TerminalTransportLogRowTable.r4.form),(32,TerminalTransportLogRowTable.r5.form),(-13968,TerminalTransportLogRowTable.r6.form),(6984,TerminalTransportLogRowTable.r7.form),(948,TerminalTransportLogRowTable.r8.form),(1580,TerminalTransportLogRowTable.r10.form),(632,TerminalTransportLogRowTable.r11.form),(316,TerminalTransportLogRowTable.r12.form),(-1896,TerminalTransportLogRowTable.r13.form),(2449,TerminalTransportLogRowTable.r14.form),(1580,TerminalTransportLogRowTable.r15.form),(1264,TerminalTransportLogRowTable.r16.form),(316,TerminalTransportLogRowTable.r17.form),(79,TerminalTransportLogRowTable.r18.form),(632,TerminalTransportLogRowTable.r20.form),(32,TerminalTransportLogRowTable.r22.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 5513784768 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,82496),(4,3856),(5,32),(6,-13968),(7,6984),(8,948),(9,632),(10,1580),(11,632),(13,-1896),(14,2449),(15,1580),(16,1264),(17,316),(18,79),(21,316),(22,32)]
private def b0wq : List (ℤ × Form) := [(82496,TerminalTransportLogRowTable.r2.form),(3856,TerminalTransportLogRowTable.r4.form),(32,TerminalTransportLogRowTable.r5.form),(-13968,TerminalTransportLogRowTable.r6.form),(6984,TerminalTransportLogRowTable.r7.form),(948,TerminalTransportLogRowTable.r8.form),(632,TerminalTransportLogRowTable.r9.form),(1580,TerminalTransportLogRowTable.r10.form),(632,TerminalTransportLogRowTable.r11.form),(-1896,TerminalTransportLogRowTable.r13.form),(2449,TerminalTransportLogRowTable.r14.form),(1580,TerminalTransportLogRowTable.r15.form),(1264,TerminalTransportLogRowTable.r16.form),(316,TerminalTransportLogRowTable.r17.form),(79,TerminalTransportLogRowTable.r18.form),(316,TerminalTransportLogRowTable.r21.form),(32,TerminalTransportLogRowTable.r22.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 5513784768 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,282218010734760896),(1,19797554410024736),(2,75557938243819544),(3,34647589689847344),(5,-190560603855416872),(8,25985536889375028),(10,43309228148958380),(11,17323691259583352),(12,8661845629791676),(13,-51971073778750056),(14,67129303630885489),(15,43309228148958380),(16,34647382519166704),(17,8661845629791676),(18,2165461407447919),(20,17323691259583352),(23,44)]
private def b0wq : List (ℤ × Form) := [(282218010734760896,TerminalTransportLogRowTable.r0.form),(19797554410024736,TerminalTransportLogRowTable.r1.form),(75557938243819544,TerminalTransportLogRowTable.r2.form),(34647589689847344,TerminalTransportLogRowTable.r3.form),(-190560603855416872,TerminalTransportLogRowTable.r5.form),(25985536889375028,TerminalTransportLogRowTable.r8.form),(43309228148958380,TerminalTransportLogRowTable.r10.form),(17323691259583352,TerminalTransportLogRowTable.r11.form),(8661845629791676,TerminalTransportLogRowTable.r12.form),(-51971073778750056,TerminalTransportLogRowTable.r13.form),(67129303630885489,TerminalTransportLogRowTable.r14.form),(43309228148958380,TerminalTransportLogRowTable.r15.form),(34647382519166704,TerminalTransportLogRowTable.r16.form),(8661845629791676,TerminalTransportLogRowTable.r17.form),(2165461407447919,TerminalTransportLogRowTable.r18.form),(17323691259583352,TerminalTransportLogRowTable.r20.form),(44,TerminalTransportLogRowTable.r23.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 681013801384680982208 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,282218010734760896),(1,19797554410024736),(2,75557938243819544),(3,34647589689847344),(5,-190560603855416872),(8,25985536889375028),(9,17323691259583352),(10,43309228148958380),(11,17323691259583352),(13,-51971073778750056),(14,67129303630885489),(15,43309228148958380),(16,34647382519166704),(17,8661845629791676),(18,2165461407447919),(21,8661845629791676),(23,44)]
private def b0wq : List (ℤ × Form) := [(282218010734760896,TerminalTransportLogRowTable.r0.form),(19797554410024736,TerminalTransportLogRowTable.r1.form),(75557938243819544,TerminalTransportLogRowTable.r2.form),(34647589689847344,TerminalTransportLogRowTable.r3.form),(-190560603855416872,TerminalTransportLogRowTable.r5.form),(25985536889375028,TerminalTransportLogRowTable.r8.form),(17323691259583352,TerminalTransportLogRowTable.r9.form),(43309228148958380,TerminalTransportLogRowTable.r10.form),(17323691259583352,TerminalTransportLogRowTable.r11.form),(-51971073778750056,TerminalTransportLogRowTable.r13.form),(67129303630885489,TerminalTransportLogRowTable.r14.form),(43309228148958380,TerminalTransportLogRowTable.r15.form),(34647382519166704,TerminalTransportLogRowTable.r16.form),(8661845629791676,TerminalTransportLogRowTable.r17.form),(2165461407447919,TerminalTransportLogRowTable.r18.form),(8661845629791676,TerminalTransportLogRowTable.r21.form),(44,TerminalTransportLogRowTable.r23.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 681013801384680982208 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,70554543894086550),(1,4949436439039830),(2,18891413884032172),(3,8661944884021872),(5,-47640146152177656),(8,6496383566206044),(10,10827305943676740),(11,4330922377470696),(12,2165461188735348),(13,-12992767132412088),(14,16782324212698947),(15,10827305943676740),(16,8661844754941392),(17,2165461188735348),(18,541365297183837),(20,4330922377470696),(24,11)]
private def b0wq : List (ℤ × Form) := [(70554543894086550,TerminalTransportLogRowTable.r0.form),(4949436439039830,TerminalTransportLogRowTable.r1.form),(18891413884032172,TerminalTransportLogRowTable.r2.form),(8661944884021872,TerminalTransportLogRowTable.r3.form),(-47640146152177656,TerminalTransportLogRowTable.r5.form),(6496383566206044,TerminalTransportLogRowTable.r8.form),(10827305943676740,TerminalTransportLogRowTable.r10.form),(4330922377470696,TerminalTransportLogRowTable.r11.form),(2165461188735348,TerminalTransportLogRowTable.r12.form),(-12992767132412088,TerminalTransportLogRowTable.r13.form),(16782324212698947,TerminalTransportLogRowTable.r14.form),(10827305943676740,TerminalTransportLogRowTable.r15.form),(8661844754941392,TerminalTransportLogRowTable.r16.form),(2165461188735348,TerminalTransportLogRowTable.r17.form),(541365297183837,TerminalTransportLogRowTable.r18.form),(4330922377470696,TerminalTransportLogRowTable.r20.form),(11,TerminalTransportLogRowTable.r24.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 170600033229512800290 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,70554543894086550),(1,4949436439039830),(2,18891413884032172),(3,8661944884021872),(5,-47640146152177656),(8,6496383566206044),(9,4330922377470696),(10,10827305943676740),(11,4330922377470696),(13,-12992767132412088),(14,16782324212698947),(15,10827305943676740),(16,8661844754941392),(17,2165461188735348),(18,541365297183837),(21,2165461188735348),(24,11)]
private def b0wq : List (ℤ × Form) := [(70554543894086550,TerminalTransportLogRowTable.r0.form),(4949436439039830,TerminalTransportLogRowTable.r1.form),(18891413884032172,TerminalTransportLogRowTable.r2.form),(8661944884021872,TerminalTransportLogRowTable.r3.form),(-47640146152177656,TerminalTransportLogRowTable.r5.form),(6496383566206044,TerminalTransportLogRowTable.r8.form),(4330922377470696,TerminalTransportLogRowTable.r9.form),(10827305943676740,TerminalTransportLogRowTable.r10.form),(4330922377470696,TerminalTransportLogRowTable.r11.form),(-12992767132412088,TerminalTransportLogRowTable.r13.form),(16782324212698947,TerminalTransportLogRowTable.r14.form),(10827305943676740,TerminalTransportLogRowTable.r15.form),(8661844754941392,TerminalTransportLogRowTable.r16.form),(2165461188735348,TerminalTransportLogRowTable.r17.form),(541365297183837,TerminalTransportLogRowTable.r18.form),(2165461188735348,TerminalTransportLogRowTable.r21.form),(11,TerminalTransportLogRowTable.r24.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 170600033229512800290 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,564436021187303416),(1,39595108800252376),(2,151115876412080352),(3,69295179345047152),(5,-381121207520272296),(8,51971073752764404),(10,86618456254607340),(11,34647382501842936),(12,17323691250921468),(13,-103942147505528808),(14,134258607194641377),(15,86618456254607340),(16,69294765003685872),(17,17323691250921468),(18,4330922812730367),(20,34647382501842936),(25,44)]
private def b0wq : List (ℤ × Form) := [(564436021187303416,TerminalTransportLogRowTable.r0.form),(39595108800252376,TerminalTransportLogRowTable.r1.form),(151115876412080352,TerminalTransportLogRowTable.r2.form),(69295179345047152,TerminalTransportLogRowTable.r3.form),(-381121207520272296,TerminalTransportLogRowTable.r5.form),(51971073752764404,TerminalTransportLogRowTable.r8.form),(86618456254607340,TerminalTransportLogRowTable.r10.form),(34647382501842936,TerminalTransportLogRowTable.r11.form),(17323691250921468,TerminalTransportLogRowTable.r12.form),(-103942147505528808,TerminalTransportLogRowTable.r13.form),(134258607194641377,TerminalTransportLogRowTable.r14.form),(86618456254607340,TerminalTransportLogRowTable.r15.form),(69294765003685872,TerminalTransportLogRowTable.r16.form),(17323691250921468,TerminalTransportLogRowTable.r17.form),(4330922812730367,TerminalTransportLogRowTable.r18.form),(34647382501842936,TerminalTransportLogRowTable.r20.form),(44,TerminalTransportLogRowTable.r25.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 1362027602085606667048 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,564436021187303416),(1,39595108800252376),(2,151115876412080352),(3,69295179345047152),(5,-381121207520272296),(8,51971073752764404),(9,34647382501842936),(10,86618456254607340),(11,34647382501842936),(13,-103942147505528808),(14,134258607194641377),(15,86618456254607340),(16,69294765003685872),(17,17323691250921468),(18,4330922812730367),(21,17323691250921468),(25,44)]
private def b0wq : List (ℤ × Form) := [(564436021187303416,TerminalTransportLogRowTable.r0.form),(39595108800252376,TerminalTransportLogRowTable.r1.form),(151115876412080352,TerminalTransportLogRowTable.r2.form),(69295179345047152,TerminalTransportLogRowTable.r3.form),(-381121207520272296,TerminalTransportLogRowTable.r5.form),(51971073752764404,TerminalTransportLogRowTable.r8.form),(34647382501842936,TerminalTransportLogRowTable.r9.form),(86618456254607340,TerminalTransportLogRowTable.r10.form),(34647382501842936,TerminalTransportLogRowTable.r11.form),(-103942147505528808,TerminalTransportLogRowTable.r13.form),(134258607194641377,TerminalTransportLogRowTable.r14.form),(86618456254607340,TerminalTransportLogRowTable.r15.form),(69294765003685872,TerminalTransportLogRowTable.r16.form),(17323691250921468,TerminalTransportLogRowTable.r17.form),(4330922812730367,TerminalTransportLogRowTable.r18.form),(17323691250921468,TerminalTransportLogRowTable.r21.form),(44,TerminalTransportLogRowTable.r25.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 1362027602085606667048 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,564436350870474024),(1,39595491492521544),(2,151131310996698640),(3,69295559037527440),(5,-381121169026859800),(8,51971068503662700),(10,86618447506104500),(11,34647379002441800),(12,17323689501220900),(13,-103942137007325400),(14,134258593634461975),(15,86618447506104500),(16,69294758004883600),(17,17323689501220900),(18,4330922375305225),(20,34647379002441800),(26,44)]
private def b0wq : List (ℤ × Form) := [(564436350870474024,TerminalTransportLogRowTable.r0.form),(39595491492521544,TerminalTransportLogRowTable.r1.form),(151131310996698640,TerminalTransportLogRowTable.r2.form),(69295559037527440,TerminalTransportLogRowTable.r3.form),(-381121169026859800,TerminalTransportLogRowTable.r5.form),(51971068503662700,TerminalTransportLogRowTable.r8.form),(86618447506104500,TerminalTransportLogRowTable.r10.form),(34647379002441800,TerminalTransportLogRowTable.r11.form),(17323689501220900,TerminalTransportLogRowTable.r12.form),(-103942137007325400,TerminalTransportLogRowTable.r13.form),(134258593634461975,TerminalTransportLogRowTable.r14.form),(86618447506104500,TerminalTransportLogRowTable.r15.form),(69294758004883600,TerminalTransportLogRowTable.r16.form),(17323689501220900,TerminalTransportLogRowTable.r17.form),(4330922375305225,TerminalTransportLogRowTable.r18.form),(34647379002441800,TerminalTransportLogRowTable.r20.form),(44,TerminalTransportLogRowTable.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 1364800265152347104952 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,564436350870474024),(1,39595491492521544),(2,151131310996698640),(3,69295559037527440),(5,-381121169026859800),(8,51971068503662700),(9,34647379002441800),(10,86618447506104500),(11,34647379002441800),(13,-103942137007325400),(14,134258593634461975),(15,86618447506104500),(16,69294758004883600),(17,17323689501220900),(18,4330922375305225),(21,17323689501220900),(26,44)]
private def b0wq : List (ℤ × Form) := [(564436350870474024,TerminalTransportLogRowTable.r0.form),(39595491492521544,TerminalTransportLogRowTable.r1.form),(151131310996698640,TerminalTransportLogRowTable.r2.form),(69295559037527440,TerminalTransportLogRowTable.r3.form),(-381121169026859800,TerminalTransportLogRowTable.r5.form),(51971068503662700,TerminalTransportLogRowTable.r8.form),(34647379002441800,TerminalTransportLogRowTable.r9.form),(86618447506104500,TerminalTransportLogRowTable.r10.form),(34647379002441800,TerminalTransportLogRowTable.r11.form),(-103942137007325400,TerminalTransportLogRowTable.r13.form),(134258593634461975,TerminalTransportLogRowTable.r14.form),(86618447506104500,TerminalTransportLogRowTable.r15.form),(69294758004883600,TerminalTransportLogRowTable.r16.form),(17323689501220900,TerminalTransportLogRowTable.r17.form),(4330922375305225,TerminalTransportLogRowTable.r18.form),(17323689501220900,TerminalTransportLogRowTable.r21.form),(44,TerminalTransportLogRowTable.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 1364800265152347104952 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate22 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLog.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLog.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLog.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLog.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
