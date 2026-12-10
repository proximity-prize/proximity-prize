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
def r4 : Row := ⟨(n (-36773) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433613) (n 1 (n 2 z z) z) z), .lt⟩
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
def r19 : Row := ⟨(n 212745599 (n 0 (n 0 (n (-300) z z) z) (n (-300) z z)) (n 0 (n (-300) z z) (n 4950 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 217988474 (n 0 (n 0 (n (-300) z z) z) (n (-300) z z)) (n (-1) (n (-300) z z) (n 4950 z z))), .lt⟩
def r26 : Row := ⟨(n (-155128375441733959476442) (n 0 (n 0 (n 59923192550 z z) z) (n 38457174297465046 z z)) (n 28133382578145948 (n 76919686781755546 z z) (n (-26752814990892446) z z))), .le⟩
def r27 : Row := ⟨(n (-155128134432460375120802) (n 0 (n 0 (n 83589924800 z z) z) (n 38457196468629726 z z)) (n 28133381484056378 (n 76919707457142726 z z) (n (-26751694171285056) z z))), .le⟩
def r28 : Row := ⟨(n (-310256750711102013688630) (n 0 (n 0 (n 119846385100 z z) z) (n 76914348552199590 z z)) (n 56266765125032194 (n 153839373478044090 z z) (n (-53505629952059388) z z))), .le⟩
def r29 : Row := ⟨(n (-310256268692554844977350) (n 0 (n 0 (n 167179849600 z z) z) (n 76914392894528950 z z)) (n 56266762936853054 (n 153839414828818450 z z) (n (-53503388312844608) z z))), .le⟩
def r30 : Row := ⟨(n 30408704 (n 0 (n 0 (n 0 (n (-9) z z) z) (n (-24) (n (-7) z z) z)) (n (-128) (n 0 (n (-20) z z) z) (n 24 z z))) (n 0 (n (-160) z z) (n 160 (n (-34) (n 5 z z) z) (n (-10) z z)))), .le⟩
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
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,750),(12,450),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(20,900),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(450,TerminalTransportSmallRowTable.r12.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(900,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,750),(12,450),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(20,900),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(450,TerminalTransportSmallRowTable.r12.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(900,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,750),(12,450),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(20,900),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(450,TerminalTransportSmallRowTable.r12.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(900,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,1650),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(24,450),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(1650,TerminalTransportSmallRowTable.r10.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(450,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,1650),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(24,450),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(1650,TerminalTransportSmallRowTable.r10.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(450,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,2600),(2,106800),(4,4800),(6,-17400),(7,8700),(8,450),(9,75),(10,1650),(13,-2700),(14,900),(15,750),(16,1800),(17,675),(18,25),(19,16),(24,450),(30,50)]
private def b0wq : List (ℤ × Form) := [(2600,TerminalTransportSmallRowTable.r1.form),(106800,TerminalTransportSmallRowTable.r2.form),(4800,TerminalTransportSmallRowTable.r4.form),(-17400,TerminalTransportSmallRowTable.r6.form),(8700,TerminalTransportSmallRowTable.r7.form),(450,TerminalTransportSmallRowTable.r8.form),(75,TerminalTransportSmallRowTable.r9.form),(1650,TerminalTransportSmallRowTable.r10.form),(-2700,TerminalTransportSmallRowTable.r13.form),(900,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(1800,TerminalTransportSmallRowTable.r16.form),(675,TerminalTransportSmallRowTable.r17.form),(25,TerminalTransportSmallRowTable.r18.form),(16,TerminalTransportSmallRowTable.r19.form),(450,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 1814305484 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,4470),(12,2682),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(20,5364),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(4470,TerminalTransportSmallRowTable.r10.form),(2682,TerminalTransportSmallRowTable.r12.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(5364,TerminalTransportSmallRowTable.r20.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,4470),(12,2682),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(20,5364),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(4470,TerminalTransportSmallRowTable.r10.form),(2682,TerminalTransportSmallRowTable.r12.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(5364,TerminalTransportSmallRowTable.r20.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,4470),(12,2682),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(20,5364),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(4470,TerminalTransportSmallRowTable.r10.form),(2682,TerminalTransportSmallRowTable.r12.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(5364,TerminalTransportSmallRowTable.r20.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,9834),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(24,2682),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(9834,TerminalTransportSmallRowTable.r10.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(2682,TerminalTransportSmallRowTable.r24.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,9834),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(24,2682),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(9834,TerminalTransportSmallRowTable.r10.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(2682,TerminalTransportSmallRowTable.r24.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(1,15496),(2,640272),(4,28800),(5,96),(6,-103896),(7,51948),(8,2682),(9,447),(10,9834),(13,-16092),(14,5364),(15,4470),(16,10728),(17,4023),(18,149),(24,2682),(25,96),(30,298)]
private def b0wq : List (ℤ × Form) := [(15496,TerminalTransportSmallRowTable.r1.form),(640272,TerminalTransportSmallRowTable.r2.form),(28800,TerminalTransportSmallRowTable.r4.form),(96,TerminalTransportSmallRowTable.r5.form),(-103896,TerminalTransportSmallRowTable.r6.form),(51948,TerminalTransportSmallRowTable.r7.form),(2682,TerminalTransportSmallRowTable.r8.form),(447,TerminalTransportSmallRowTable.r9.form),(9834,TerminalTransportSmallRowTable.r10.form),(-16092,TerminalTransportSmallRowTable.r13.form),(5364,TerminalTransportSmallRowTable.r14.form),(4470,TerminalTransportSmallRowTable.r15.form),(10728,TerminalTransportSmallRowTable.r16.form),(4023,TerminalTransportSmallRowTable.r17.form),(149,TerminalTransportSmallRowTable.r18.form),(2682,TerminalTransportSmallRowTable.r24.form),(96,TerminalTransportSmallRowTable.r25.form),(298,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 10900730700 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,70333456445364870),(12,42200073867218922),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(20,84400147734437844),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(70333456445364870,TerminalTransportSmallRowTable.r10.form),(42200073867218922,TerminalTransportSmallRowTable.r12.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(84400147734437844,TerminalTransportSmallRowTable.r20.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,70333456445364870),(12,42200073867218922),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(20,84400147734437844),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(70333456445364870,TerminalTransportSmallRowTable.r10.form),(42200073867218922,TerminalTransportSmallRowTable.r12.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(84400147734437844,TerminalTransportSmallRowTable.r20.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,70333456445364870),(12,42200073867218922),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(20,84400147734437844),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(70333456445364870,TerminalTransportSmallRowTable.r10.form),(42200073867218922,TerminalTransportSmallRowTable.r12.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(84400147734437844,TerminalTransportSmallRowTable.r20.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,154733604179802714),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(24,42200073867218922),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(154733604179802714,TerminalTransportSmallRowTable.r10.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(42200073867218922,TerminalTransportSmallRowTable.r24.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,154733604179802714),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(24,42200073867218922),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(154733604179802714,TerminalTransportSmallRowTable.r10.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(42200073867218922,TerminalTransportSmallRowTable.r24.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,1049068848388781018),(1,177478635354954734),(2,462037198702540778),(3,1737772583950),(5,-815868094766232492),(8,42200073867218922),(9,7033345644536487),(10,154733604179802714),(13,-253200443203313532),(14,84400147734437844),(15,70333456445364870),(16,168800295468875688),(17,63300110800828383),(18,2344448548178829),(24,42200073867218922),(26,29),(30,4688897096357658)]
private def b0wq : List (ℤ × Form) := [(1049068848388781018,TerminalTransportSmallRowTable.r0.form),(177478635354954734,TerminalTransportSmallRowTable.r1.form),(462037198702540778,TerminalTransportSmallRowTable.r2.form),(1737772583950,TerminalTransportSmallRowTable.r3.form),(-815868094766232492,TerminalTransportSmallRowTable.r5.form),(42200073867218922,TerminalTransportSmallRowTable.r8.form),(7033345644536487,TerminalTransportSmallRowTable.r9.form),(154733604179802714,TerminalTransportSmallRowTable.r10.form),(-253200443203313532,TerminalTransportSmallRowTable.r13.form),(84400147734437844,TerminalTransportSmallRowTable.r14.form),(70333456445364870,TerminalTransportSmallRowTable.r15.form),(168800295468875688,TerminalTransportSmallRowTable.r16.form),(63300110800828383,TerminalTransportSmallRowTable.r17.form),(2344448548178829,TerminalTransportSmallRowTable.r18.form),(42200073867218922,TerminalTransportSmallRowTable.r24.form),(29,TerminalTransportSmallRowTable.r26.form),(4688897096357658,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 22851349937422604494 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,422000722260845670),(12,253200433356507402),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(20,506400866713014804),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(422000722260845670,TerminalTransportSmallRowTable.r10.form),(253200433356507402,TerminalTransportSmallRowTable.r12.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(506400866713014804,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,422000722260845670),(12,253200433356507402),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(20,506400866713014804),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(422000722260845670,TerminalTransportSmallRowTable.r10.form),(253200433356507402,TerminalTransportSmallRowTable.r12.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(506400866713014804,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,422000722260845670),(12,253200433356507402),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(20,506400866713014804),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(422000722260845670,TerminalTransportSmallRowTable.r10.form),(253200433356507402,TerminalTransportSmallRowTable.r12.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(506400866713014804,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,928401588973860474),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(24,253200433356507402),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(928401588973860474,TerminalTransportSmallRowTable.r10.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(253200433356507402,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,928401588973860474),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(24,253200433356507402),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(928401588973860474,TerminalTransportSmallRowTable.r10.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(253200433356507402,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,6294416963560627068),(1,1064875888730296724),(2,2772417925987284048),(3,14544646915200),(5,-4895208378225809772),(8,253200433356507402),(9,42200072226084567),(10,928401588973860474),(13,-1519202600139044412),(14,506400866713014804),(15,422000722260845670),(16,1012801733426029608),(17,379800650034761103),(18,14066690742028189),(24,253200433356507402),(27,174),(30,28133381484056378)]
private def b0wq : List (ℤ × Form) := [(6294416963560627068,TerminalTransportSmallRowTable.r0.form),(1064875888730296724,TerminalTransportSmallRowTable.r1.form),(2772417925987284048,TerminalTransportSmallRowTable.r2.form),(14544646915200,TerminalTransportSmallRowTable.r3.form),(-4895208378225809772,TerminalTransportSmallRowTable.r5.form),(253200433356507402,TerminalTransportSmallRowTable.r8.form),(42200072226084567,TerminalTransportSmallRowTable.r9.form),(928401588973860474,TerminalTransportSmallRowTable.r10.form),(-1519202600139044412,TerminalTransportSmallRowTable.r13.form),(506400866713014804,TerminalTransportSmallRowTable.r14.form),(422000722260845670,TerminalTransportSmallRowTable.r15.form),(1012801733426029608,TerminalTransportSmallRowTable.r16.form),(379800650034761103,TerminalTransportSmallRowTable.r17.form),(14066690742028189,TerminalTransportSmallRowTable.r18.form),(253200433356507402,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r27.form),(28133381484056378,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 177993992858977727844 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,844001476875482910),(12,506400886125289746),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(20,1012801772250579492),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(844001476875482910,TerminalTransportSmallRowTable.r10.form),(506400886125289746,TerminalTransportSmallRowTable.r12.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(1012801772250579492,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,844001476875482910),(12,506400886125289746),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(20,1012801772250579492),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(844001476875482910,TerminalTransportSmallRowTable.r10.form),(506400886125289746,TerminalTransportSmallRowTable.r12.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(1012801772250579492,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,844001476875482910),(12,506400886125289746),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(20,1012801772250579492),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(844001476875482910,TerminalTransportSmallRowTable.r10.form),(506400886125289746,TerminalTransportSmallRowTable.r12.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(1012801772250579492,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,1856803249126062402),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(24,506400886125289746),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(1856803249126062402,TerminalTransportSmallRowTable.r10.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(506400886125289746,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,1856803249126062402),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(24,506400886125289746),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(1856803249126062402,TerminalTransportSmallRowTable.r10.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(506400886125289746,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,12588826173671558772),(1,2129743623076289860),(2,5544446381350165704),(3,20853271007400),(5,-9790417131755601756),(8,506400886125289746),(9,84400147687548291),(10,1856803249126062402),(13,-3038405316751738476),(14,1012801772250579492),(15,844001476875482910),(16,2025603544501158984),(17,759601329187934619),(18,28133382562516097),(24,506400886125289746),(28,174),(30,56266765125032194)]
private def b0wq : List (ℤ × Form) := [(12588826173671558772,TerminalTransportSmallRowTable.r0.form),(2129743623076289860,TerminalTransportSmallRowTable.r1.form),(5544446381350165704,TerminalTransportSmallRowTable.r2.form),(20853271007400,TerminalTransportSmallRowTable.r3.form),(-9790417131755601756,TerminalTransportSmallRowTable.r5.form),(506400886125289746,TerminalTransportSmallRowTable.r8.form),(84400147687548291,TerminalTransportSmallRowTable.r9.form),(1856803249126062402,TerminalTransportSmallRowTable.r10.form),(-3038405316751738476,TerminalTransportSmallRowTable.r13.form),(1012801772250579492,TerminalTransportSmallRowTable.r14.form),(844001476875482910,TerminalTransportSmallRowTable.r15.form),(2025603544501158984,TerminalTransportSmallRowTable.r16.form),(759601329187934619,TerminalTransportSmallRowTable.r17.form),(28133382562516097,TerminalTransportSmallRowTable.r18.form),(506400886125289746,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r28.form),(56266765125032194,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 274216198906037640396 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,844001444052795810),(12,506400866431677486),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(20,1012801732863354972),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(844001444052795810,TerminalTransportSmallRowTable.r10.form),(506400866431677486,TerminalTransportSmallRowTable.r12.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(1012801732863354972,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 355987985374921842156 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,844001444052795810),(12,506400866431677486),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(20,1012801732863354972),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(844001444052795810,TerminalTransportSmallRowTable.r10.form),(506400866431677486,TerminalTransportSmallRowTable.r12.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(1012801732863354972,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 355987985374921842156 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,844001444052795810),(12,506400866431677486),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(20,1012801732863354972),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(844001444052795810,TerminalTransportSmallRowTable.r10.form),(506400866431677486,TerminalTransportSmallRowTable.r12.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(1012801732863354972,TerminalTransportSmallRowTable.r20.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 355987985374921842156 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,1856803176916150782),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(24,506400866431677486),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(1856803176916150782,TerminalTransportSmallRowTable.r10.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(506400866431677486,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 355987985374921842156 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,1856803176916150782),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(24,506400866431677486),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(1856803176916150782,TerminalTransportSmallRowTable.r10.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(506400866431677486,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 355987985374921842156 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,12588833920127440692),(1,2129751776277426500),(2,5544835848894244464),(3,29089293830400),(5,-9790416751012431396),(8,506400866431677486),(9,84400144405279581),(10,1856803176916150782),(13,-3038405198590064916),(14,1012801732863354972),(15,844001444052795810),(16,2025603465726709944),(17,759601299647516229),(18,28133381468426527),(24,506400866431677486),(29,174),(30,56266762936853054)]
private def b0wq : List (ℤ × Form) := [(12588833920127440692,TerminalTransportSmallRowTable.r0.form),(2129751776277426500,TerminalTransportSmallRowTable.r1.form),(5544835848894244464,TerminalTransportSmallRowTable.r2.form),(29089293830400,TerminalTransportSmallRowTable.r3.form),(-9790416751012431396,TerminalTransportSmallRowTable.r5.form),(506400866431677486,TerminalTransportSmallRowTable.r8.form),(84400144405279581,TerminalTransportSmallRowTable.r9.form),(1856803176916150782,TerminalTransportSmallRowTable.r10.form),(-3038405198590064916,TerminalTransportSmallRowTable.r13.form),(1012801732863354972,TerminalTransportSmallRowTable.r14.form),(844001444052795810,TerminalTransportSmallRowTable.r15.form),(2025603465726709944,TerminalTransportSmallRowTable.r16.form),(759601299647516229,TerminalTransportSmallRowTable.r17.form),(28133381468426527,TerminalTransportSmallRowTable.r18.form),(506400866431677486,TerminalTransportSmallRowTable.r24.form),(174,TerminalTransportSmallRowTable.r29.form),(56266762936853054,TerminalTransportSmallRowTable.r30.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 355987985374921842156 x hx h (by decide)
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (36773 : ℚ))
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
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433613 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((212745599 : ℚ) + ((-(300 : ℚ)) * (x 4)) + ((-(300 : ℚ)) * (x 5)) + ((4950 : ℚ) * (x 6)) + ((-(300 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate25 (x : ℕ → ℚ) : Prop := (((217988474 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(300 : ℚ)) * (x 4)) + ((-(300 : ℚ)) * (x 5)) + ((4950 : ℚ) * (x 6)) + ((-(300 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(155128375441733959476442 : ℚ)) + ((28133382578145948 : ℚ) * (x 2)) + ((76919686781755546 : ℚ) * (x 4)) + ((38457174297465046 : ℚ) * (x 5)) + ((-(26752814990892446 : ℚ)) * (x 6)) + ((59923192550 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(155128134432460375120802 : ℚ)) + ((28133381484056378 : ℚ) * (x 2)) + ((76919707457142726 : ℚ) * (x 4)) + ((38457196468629726 : ℚ) * (x 5)) + ((-(26751694171285056 : ℚ)) * (x 6)) + ((83589924800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(310256750711102013688630 : ℚ)) + ((56266765125032194 : ℚ) * (x 2)) + ((153839373478044090 : ℚ) * (x 4)) + ((76914348552199590 : ℚ) * (x 5)) + ((-(53505629952059388 : ℚ)) * (x 6)) + ((119846385100 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(310256268692554844977350 : ℚ)) + ((56266762936853054 : ℚ) * (x 2)) + ((153839414828818450 : ℚ) * (x 4)) + ((76914392894528950 : ℚ) * (x 5)) + ((-(53503388312844608 : ℚ)) * (x 6)) + ((167179849600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalTransportSmall.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((30408704 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(128 : ℚ)) * (x 5)) + ((160 : ℚ) * (x 6)) + ((-(34 : ℚ)) * (x 10)) + ((-(24 : ℚ)) * (x 11)) + ((24 : ℚ) * (x 13)) + ((-(10 : ℚ)) * (x 14)) + ((-(9 : ℚ)) * (x 15)) + ((-(20 : ℚ)) * (x 17)) + ((5 : ℚ) * (x 18)) + ((-(7 : ℚ)) * (x 19))) ≤ (0 : ℚ))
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
