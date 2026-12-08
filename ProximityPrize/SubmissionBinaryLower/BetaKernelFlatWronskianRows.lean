import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelFlatWronskian
section Merged_BetaKernelFlatWronskian
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace FlatWronskianRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 1048576 (n 0 (n (-4) z (n 1 z z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n (-2) z (n (-1) z z)) z) (n 0 (n (-2) z (n 2 z z)) z)), .le⟩
def r13 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r20 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r21 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r22 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
end FlatWronskianRowTable
namespace flatWronskian
open FlatWronskianRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 13) || [13,14,15].contains i
def active1 (i : ℕ) : Bool := (i < 13) || [13,14,16].contains i
def active2 (i : ℕ) : Bool := (i < 13) || [13,15,17].contains i
def active3 (i : ℕ) : Bool := (i < 13) || [13,16,17].contains i
def active4 (i : ℕ) : Bool := (i < 13) || [14,15,18].contains i
def active5 (i : ℕ) : Bool := (i < 13) || [14,16,18].contains i
def active6 (i : ℕ) : Bool := (i < 13) || [15,17,18].contains i
def active7 (i : ℕ) : Bool := (i < 13) || [16,17,18].contains i
def active8 (i : ℕ) : Bool := (i < 13) || [14,15,19].contains i
def active9 (i : ℕ) : Bool := (i < 13) || [14,16,19].contains i
def active10 (i : ℕ) : Bool := (i < 13) || [15,17,19].contains i
def active11 (i : ℕ) : Bool := (i < 13) || [16,17,19].contains i
def active12 (i : ℕ) : Bool := (i < 13) || [14,15,20].contains i
def active13 (i : ℕ) : Bool := (i < 13) || [14,16,20].contains i
def active14 (i : ℕ) : Bool := (i < 13) || [15,17,20].contains i
def active15 (i : ℕ) : Bool := (i < 13) || [16,17,20].contains i
def active16 (i : ℕ) : Bool := (i < 13) || [14,15,21].contains i
def active17 (i : ℕ) : Bool := (i < 13) || [14,16,21].contains i
def active18 (i : ℕ) : Bool := (i < 13) || [15,17,21].contains i
def active19 (i : ℕ) : Bool := (i < 13) || [16,17,21].contains i
def active20 (i : ℕ) : Bool := (i < 13) || [14,15,22].contains i
def active21 (i : ℕ) : Bool := (i < 13) || [14,16,22].contains i
def active22 (i : ℕ) : Bool := (i < 13) || [15,17,22].contains i
def active23 (i : ℕ) : Bool := (i < 13) || [16,17,22].contains i
def active (branch : Fin 24) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23] branch
def Satisfies (branch : Fin 24) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 13
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 171431679 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 171431679 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 171431679 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,2420),(3,160),(5,-160),(6,80),(7,40),(8,80),(9,40),(13,1)]
private def b0wq : List (ℤ × Form) := [(2420,FlatWronskianRowTable.r1.form),(160,FlatWronskianRowTable.r3.form),(-160,FlatWronskianRowTable.r5.form),(80,FlatWronskianRowTable.r6.form),(40,FlatWronskianRowTable.r7.form),(80,FlatWronskianRowTable.r8.form),(40,FlatWronskianRowTable.r9.form),(1,FlatWronskianRowTable.r13.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 171431679 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 342863357 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 342863357 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 342863357 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(1,4840),(3,320),(4,2),(5,-320),(6,160),(7,79),(8,158),(9,79),(18,2)]
private def b0wq : List (ℤ × Form) := [(4840,FlatWronskianRowTable.r1.form),(320,FlatWronskianRowTable.r3.form),(2,FlatWronskianRowTable.r4.form),(-320,FlatWronskianRowTable.r5.form),(160,FlatWronskianRowTable.r6.form),(79,FlatWronskianRowTable.r7.form),(158,FlatWronskianRowTable.r8.form),(79,FlatWronskianRowTable.r9.form),(2,FlatWronskianRowTable.r18.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 342863357 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,71575435198601532),(2,18974359193453330),(3,18974288567084930),(4,-64963842223437570),(5,89430420015065340),(7,23538879110212251),(8,2362548212891832),(9,5652795107199183),(10,17886084003013068),(11,17886084003013068),(12,8943042001506534),(14,17886084003013068),(19,15)]
private def b0wq : List (ℤ × Form) := [(71575435198601532,FlatWronskianRowTable.r0.form),(18974359193453330,FlatWronskianRowTable.r2.form),(18974288567084930,FlatWronskianRowTable.r3.form),(-64963842223437570,FlatWronskianRowTable.r4.form),(89430420015065340,FlatWronskianRowTable.r5.form),(23538879110212251,FlatWronskianRowTable.r7.form),(2362548212891832,FlatWronskianRowTable.r8.form),(5652795107199183,FlatWronskianRowTable.r9.form),(17886084003013068,FlatWronskianRowTable.r10.form),(17886084003013068,FlatWronskianRowTable.r11.form),(8943042001506534,FlatWronskianRowTable.r12.form),(17886084003013068,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 556995261138715392659 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,71575435198601532),(2,18974359193453330),(3,18974288567084930),(4,-64963842223437570),(5,89430420015065340),(7,23538879110212251),(8,2362548212891832),(9,5652795107199183),(10,17886084003013068),(11,17886084003013068),(12,8943042001506534),(14,17886084003013068),(19,15)]
private def b0wq : List (ℤ × Form) := [(71575435198601532,FlatWronskianRowTable.r0.form),(18974359193453330,FlatWronskianRowTable.r2.form),(18974288567084930,FlatWronskianRowTable.r3.form),(-64963842223437570,FlatWronskianRowTable.r4.form),(89430420015065340,FlatWronskianRowTable.r5.form),(23538879110212251,FlatWronskianRowTable.r7.form),(2362548212891832,FlatWronskianRowTable.r8.form),(5652795107199183,FlatWronskianRowTable.r9.form),(17886084003013068,FlatWronskianRowTable.r10.form),(17886084003013068,FlatWronskianRowTable.r11.form),(8943042001506534,FlatWronskianRowTable.r12.form),(17886084003013068,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 556995261138715392659 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,117152893833208332),(2,30358974709525328),(3,30358861707335888),(4,-103942147557500112),(5,143088672024104544),(8,2025278796996344),(9,20501792065529443),(10,31469281713220613),(11,25985536889375028),(12,12992768444687514),(15,1096748964769117),(17,25985536889375028),(19,24)]
private def b0wq : List (ℤ × Form) := [(117152893833208332,FlatWronskianRowTable.r0.form),(30358974709525328,FlatWronskianRowTable.r2.form),(30358861707335888,FlatWronskianRowTable.r3.form),(-103942147557500112,FlatWronskianRowTable.r4.form),(143088672024104544,FlatWronskianRowTable.r5.form),(2025278796996344,FlatWronskianRowTable.r8.form),(20501792065529443,FlatWronskianRowTable.r9.form),(31469281713220613,FlatWronskianRowTable.r10.form),(25985536889375028,FlatWronskianRowTable.r11.form),(12992768444687514,FlatWronskianRowTable.r12.form),(1096748964769117,FlatWronskianRowTable.r15.form),(25985536889375028,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 431168690661631474490 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,208307811102421932),(2,53128205741669324),(3,53128007987837804),(4,-181898758225625196),(5,250405176042182952),(8,1350739965205368),(9,35603948873484246),(10,55345430239328352),(11,42184442662098948),(12,21092221331049474),(16,3290246894307351),(17,45474689556406299),(19,42)]
private def b0wq : List (ℤ × Form) := [(208307811102421932,FlatWronskianRowTable.r0.form),(53128205741669324,FlatWronskianRowTable.r2.form),(53128007987837804,FlatWronskianRowTable.r3.form),(-181898758225625196,FlatWronskianRowTable.r4.form),(250405176042182952,FlatWronskianRowTable.r5.form),(1350739965205368,FlatWronskianRowTable.r8.form),(35603948873484246,FlatWronskianRowTable.r9.form),(55345430239328352,FlatWronskianRowTable.r10.form),(42184442662098948,FlatWronskianRowTable.r11.form),(21092221331049474,FlatWronskianRowTable.r12.form),(3290246894307351,FlatWronskianRowTable.r16.form),(45474689556406299,FlatWronskianRowTable.r17.form),(42,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 179533435791466651220 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,71575414786801098),(2,18973545358090460),(3,18973408818435260),(4,-64963835662060440),(5,89430476895858510),(7,23538870141444369),(8,2362501834959483),(9,5652774762272667),(10,17886095379171702),(11,17886095379171702),(12,8943047689585851),(14,17886095379171702),(20,15)]
private def b0wq : List (ℤ × Form) := [(71575414786801098,FlatWronskianRowTable.r0.form),(18973545358090460,FlatWronskianRowTable.r2.form),(18973408818435260,FlatWronskianRowTable.r3.form),(-64963835662060440,FlatWronskianRowTable.r4.form),(89430476895858510,FlatWronskianRowTable.r5.form),(23538870141444369,FlatWronskianRowTable.r7.form),(2362501834959483,FlatWronskianRowTable.r8.form),(5652774762272667,FlatWronskianRowTable.r9.form),(17886095379171702,FlatWronskianRowTable.r10.form),(17886095379171702,FlatWronskianRowTable.r11.form),(8943047689585851,FlatWronskianRowTable.r12.form),(17886095379171702,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 557510632020744133421 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,71575414786801098),(2,18973545358090460),(3,18973408818435260),(4,-64963835662060440),(5,89430476895858510),(7,23538870141444369),(8,2362501834959483),(9,5652774762272667),(10,17886095379171702),(11,17886095379171702),(12,8943047689585851),(14,17886095379171702),(20,15)]
private def b0wq : List (ℤ × Form) := [(71575414786801098,FlatWronskianRowTable.r0.form),(18973545358090460,FlatWronskianRowTable.r2.form),(18973408818435260,FlatWronskianRowTable.r3.form),(-64963835662060440,FlatWronskianRowTable.r4.form),(89430476895858510,FlatWronskianRowTable.r5.form),(23538870141444369,FlatWronskianRowTable.r7.form),(2362501834959483,FlatWronskianRowTable.r8.form),(5652774762272667,FlatWronskianRowTable.r9.form),(17886095379171702,FlatWronskianRowTable.r10.form),(17886095379171702,FlatWronskianRowTable.r11.form),(8943047689585851,FlatWronskianRowTable.r12.form),(17886095379171702,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 557510632020744133421 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,14644110250091538),(2,3794709071618092),(3,3794681763687052),(4,-12992767132412088),(5,17886095379171702),(8,253148838504351),(9,2562718256579442),(10,3933665309626602),(11,3248191783103022),(12,1624095891551511),(15,137094705304716),(17,3248191783103022),(20,3)]
private def b0wq : List (ℤ × Form) := [(14644110250091538,FlatWronskianRowTable.r0.form),(3794709071618092,FlatWronskianRowTable.r2.form),(3794681763687052,FlatWronskianRowTable.r3.form),(-12992767132412088,FlatWronskianRowTable.r4.form),(17886095379171702,FlatWronskianRowTable.r5.form),(253148838504351,FlatWronskianRowTable.r8.form),(2562718256579442,FlatWronskianRowTable.r9.form),(3933665309626602,FlatWronskianRowTable.r10.form),(3248191783103022,FlatWronskianRowTable.r11.form),(1624095891551511,FlatWronskianRowTable.r12.form),(137094705304716,FlatWronskianRowTable.r15.form),(3248191783103022,FlatWronskianRowTable.r17.form),(3,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 53998705548653877634 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,104153908214297358),(2,26562963501326644),(3,26562772345809364),(4,-90949369926884616),(5,125202667654201914),(8,675284227092729),(9,17801933090751378),(10,27672751872690930),(11,21092206018064562),(12,10546103009032281),(16,1645136463656592),(17,22737342481721154),(20,21)]
private def b0wq : List (ℤ × Form) := [(104153908214297358,FlatWronskianRowTable.r0.form),(26562963501326644,FlatWronskianRowTable.r2.form),(26562772345809364,FlatWronskianRowTable.r3.form),(-90949369926884616,FlatWronskianRowTable.r4.form),(125202667654201914,FlatWronskianRowTable.r5.form),(675284227092729,FlatWronskianRowTable.r8.form),(17801933090751378,FlatWronskianRowTable.r9.form),(27672751872690930,FlatWronskianRowTable.r10.form),(21092206018064562,FlatWronskianRowTable.r11.form),(10546103009032281,FlatWronskianRowTable.r12.form),(1645136463656592,FlatWronskianRowTable.r16.form),(22737342481721154,FlatWronskianRowTable.r17.form),(21,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 90482777610791984038 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,9543391355041826),(2,2529914557862156),(3,2529905141013036),(4,-8661845625460734),(5,11924055996046670),(7,3138517213125700),(8,315006428228065),(9,753706013916366),(10,2384811199209334),(11,2384811199209334),(12,1192405599604667),(14,2384811199209334),(21,1)]
private def b0wq : List (ℤ × Form) := [(9543391355041826,FlatWronskianRowTable.r0.form),(2529914557862156,FlatWronskianRowTable.r2.form),(2529905141013036,FlatWronskianRowTable.r3.form),(-8661845625460734,FlatWronskianRowTable.r4.form),(11924055996046670,FlatWronskianRowTable.r5.form),(3138517213125700,FlatWronskianRowTable.r7.form),(315006428228065,FlatWronskianRowTable.r8.form),(753706013916366,FlatWronskianRowTable.r9.form),(2384811199209334,FlatWronskianRowTable.r10.form),(2384811199209334,FlatWronskianRowTable.r11.form),(1192405599604667,FlatWronskianRowTable.r12.form),(2384811199209334,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 74266034781302452770 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,9543391355041826),(2,2529914557862156),(3,2529905141013036),(4,-8661845625460734),(5,11924055996046670),(7,3138517213125700),(8,315006428228065),(9,753706013916366),(10,2384811199209334),(11,2384811199209334),(12,1192405599604667),(14,2384811199209334),(21,1)]
private def b0wq : List (ℤ × Form) := [(9543391355041826,FlatWronskianRowTable.r0.form),(2529914557862156,FlatWronskianRowTable.r2.form),(2529905141013036,FlatWronskianRowTable.r3.form),(-8661845625460734,FlatWronskianRowTable.r4.form),(11924055996046670,FlatWronskianRowTable.r5.form),(3138517213125700,FlatWronskianRowTable.r7.form),(315006428228065,FlatWronskianRowTable.r8.form),(753706013916366,FlatWronskianRowTable.r9.form),(2384811199209334,FlatWronskianRowTable.r10.form),(2384811199209334,FlatWronskianRowTable.r11.form),(1192405599604667,FlatWronskianRowTable.r12.form),(2384811199209334,FlatWronskianRowTable.r14.form),(1,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 74266034781302452770 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,234305787549263436),(2,60717949388691744),(3,60717723384312864),(4,-207884295011057616),(5,286177343905120080),(8,4050557591967152),(9,41003584110556879),(10,62938563394971929),(11,51971073752764404),(12,25985536876382202),(15,2193497928441505),(17,51971073752764404),(21,24)]
private def b0wq : List (ℤ × Form) := [(234305787549263436,FlatWronskianRowTable.r0.form),(60717949388691744,FlatWronskianRowTable.r2.form),(60717723384312864,FlatWronskianRowTable.r3.form),(-207884295011057616,FlatWronskianRowTable.r4.form),(286177343905120080,FlatWronskianRowTable.r5.form),(4050557591967152,FlatWronskianRowTable.r8.form),(41003584110556879,FlatWronskianRowTable.r9.form),(62938563394971929,FlatWronskianRowTable.r10.form),(51971073752764404,FlatWronskianRowTable.r11.form),(25985536876382202,FlatWronskianRowTable.r12.form),(2193497928441505,FlatWronskianRowTable.r15.form),(51971073752764404,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 862337380890647912322 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,19838839142692168),(2,5059829115724312),(3,5059810282026072),(4,-17323691250921468),(5,23848111992093340),(8,128641901383786),(9,3390852271969722),(10,5270993353491012),(11,4017565965810152),(12,2008782982905076),(16,313356846920215),(17,4330922812730367),(21,2)]
private def b0wq : List (ℤ × Form) := [(19838839142692168,FlatWronskianRowTable.r0.form),(5059829115724312,FlatWronskianRowTable.r2.form),(5059810282026072,FlatWronskianRowTable.r3.form),(-17323691250921468,FlatWronskianRowTable.r4.form),(23848111992093340,FlatWronskianRowTable.r5.form),(128641901383786,FlatWronskianRowTable.r8.form),(3390852271969722,FlatWronskianRowTable.r9.form),(5270993353491012,FlatWronskianRowTable.r10.form),(4017565965810152,FlatWronskianRowTable.r11.form),(2008782982905076,FlatWronskianRowTable.r12.form),(313356846920215,FlatWronskianRowTable.r16.form),(4330922812730367,FlatWronskianRowTable.r17.form),(2,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 17098422447659918756 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,47716943167342174),(2,12649030232402200),(3,12648939205965400),(4,-43309223753052250),(5,59620317900762130),(7,15692580086449912),(8,1575001222518759),(9,3768516506297486),(10,11924063580152426),(11,11924063580152426),(12,5962031790076213),(14,11924063580152426),(22,5)]
private def b0wq : List (ℤ × Form) := [(47716943167342174,FlatWronskianRowTable.r0.form),(12649030232402200,FlatWronskianRowTable.r2.form),(12648939205965400,FlatWronskianRowTable.r3.form),(-43309223753052250,FlatWronskianRowTable.r4.form),(59620317900762130,FlatWronskianRowTable.r5.form),(15692580086449912,FlatWronskianRowTable.r7.form),(1575001222518759,FlatWronskianRowTable.r8.form),(3768516506297486,FlatWronskianRowTable.r9.form),(11924063580152426,FlatWronskianRowTable.r10.form),(11924063580152426,FlatWronskianRowTable.r11.form),(5962031790076213,FlatWronskianRowTable.r12.form),(11924063580152426,FlatWronskianRowTable.r14.form),(5,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 371673754494531424358 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,47716943167342174),(2,12649030232402200),(3,12648939205965400),(4,-43309223753052250),(5,59620317900762130),(7,15692580086449912),(8,1575001222518759),(9,3768516506297486),(10,11924063580152426),(11,11924063580152426),(12,5962031790076213),(14,11924063580152426),(22,5)]
private def b0wq : List (ℤ × Form) := [(47716943167342174,FlatWronskianRowTable.r0.form),(12649030232402200,FlatWronskianRowTable.r2.form),(12648939205965400,FlatWronskianRowTable.r3.form),(-43309223753052250,FlatWronskianRowTable.r4.form),(59620317900762130,FlatWronskianRowTable.r5.form),(15692580086449912,FlatWronskianRowTable.r7.form),(1575001222518759,FlatWronskianRowTable.r8.form),(3768516506297486,FlatWronskianRowTable.r9.form),(11924063580152426,FlatWronskianRowTable.r10.form),(11924063580152426,FlatWronskianRowTable.r11.form),(5962031790076213,FlatWronskianRowTable.r12.form),(11924063580152426,FlatWronskianRowTable.r14.form),(5,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 371673754494531424358 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,234305763884311380),(2,60715345115530560),(3,60714908188633920),(4,-207884274014650800),(5,286177525923658224),(8,4050381414044080),(9,41003492084769065),(10,62938644922556335),(11,51971068503662700),(12,25985534251831350),(15,2193515283778727),(17,51971068503662700),(22,24)]
private def b0wq : List (ℤ × Form) := [(234305763884311380,FlatWronskianRowTable.r0.form),(60715345115530560,FlatWronskianRowTable.r2.form),(60714908188633920,FlatWronskianRowTable.r3.form),(-207884274014650800,FlatWronskianRowTable.r4.form),(286177525923658224,FlatWronskianRowTable.r5.form),(4050381414044080,FlatWronskianRowTable.r8.form),(41003492084769065,FlatWronskianRowTable.r9.form),(62938644922556335,FlatWronskianRowTable.r10.form),(51971068503662700,FlatWronskianRowTable.r11.form),(25985534251831350,FlatWronskianRowTable.r12.form),(2193515283778727,FlatWronskianRowTable.r15.form),(51971068503662700,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 863979288345847005486 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,138871877549627032),(2,35417284650726160),(3,35417029776703120),(4,-121265826508546300),(5,166936890122133964),(8,900378969006562),(9,23735910775800394),(10,36897002478472756),(11,28122941343357848),(12,14061470671678924),(16,2193515283778727),(17,30316456627136575),(22,14)]
private def b0wq : List (ℤ × Form) := [(138871877549627032,FlatWronskianRowTable.r0.form),(35417284650726160,FlatWronskianRowTable.r2.form),(35417029776703120,FlatWronskianRowTable.r3.form),(-121265826508546300,FlatWronskianRowTable.r4.form),(166936890122133964,FlatWronskianRowTable.r5.form),(900378969006562,FlatWronskianRowTable.r8.form),(23735910775800394,FlatWronskianRowTable.r9.form),(36897002478472756,FlatWronskianRowTable.r10.form),(28122941343357848,FlatWronskianRowTable.r11.form),(14061470671678924,FlatWronskianRowTable.r12.form),(2193515283778727,FlatWronskianRowTable.r16.form),(30316456627136575,FlatWronskianRowTable.r17.form),(14,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 120643703420364309196 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
end flatWronskian
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelFlatWronskian

-- merged module BetaKernelFlatWronskianRows
section Merged_BetaKernelFlatWronskianRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
open FlatWronskianRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.flatWronskian.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.flatWronskian.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.flatWronskian.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.flatWronskian.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.flatWronskian.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.flatWronskian.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.flatWronskian.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.flatWronskian.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.flatWronskian.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.flatWronskian.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.flatWronskian.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((1048576 : ℚ) + (x 11)) ≤ ((x 9) + (x 8) + (x 12) + ((4 : ℚ) * (x 3))))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.flatWronskian.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 12)) ≤ ((x 11) + ((2 : ℚ) * (x 3)) + ((2 : ℚ) * (x 4))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.flatWronskian.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.flatWronskian.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.flatWronskian.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 8))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.flatWronskian.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 9))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.flatWronskian.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.flatWronskian.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.flatWronskian.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate13 x ∨ Predicate18 x ∨ Predicate19 x ∨ Predicate20 x ∨ Predicate21 x ∨ Predicate22 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate14 x ∨ Predicate17 x
def PolarLower (x : ℕ → ℚ) : Prop := Predicate15 x ∨ Predicate16 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case0.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate15 x hx u
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case1.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate16 x hx u
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case2.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate15 x hx u
  · exact predicate17 x hx h
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case3.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate16 x hx u
  · exact predicate17 x hx h
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case4.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate18 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case5.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate18 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case6.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case7.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case8.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate19 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case9.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate19 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case10.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate19 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case11.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case12.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate20 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case13.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate20 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case14.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate20 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case15.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate20 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case16.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate21 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case17.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate21 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case18.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate21 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case19.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate21 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case20.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate22 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case21.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate22 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case22.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate22 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case23.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate22 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (price : PriceFailure x) (companion : CompanionUpper x) (polar : PolarLower x) : False := by
  have rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i := by
    suffices proof : ∀ i : Fin 13, BetaKernel.flatWronskian.Holds x i.val by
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
  rcases price with p|p|p|p|p|p <;> rcases companion with h|h <;> rcases polar with u|u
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian

end Merged_BetaKernelFlatWronskianRows
