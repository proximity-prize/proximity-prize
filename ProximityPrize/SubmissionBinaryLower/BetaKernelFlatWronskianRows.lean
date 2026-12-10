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
def r3 : Row := ⟨(n (-36773) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433613) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 1048576 (n 0 (n (-4) z (n 1 z z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) (n (-1) z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n (-2) z (n (-1) z z)) z) (n 0 (n 0 z (n 2 z z)) (n 2 z z))), .le⟩
def r13 : Row := ⟨(n 210927319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n 216170194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n (-23883137167532067343652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r20 : Row := ⟨(n (-23883103459339244295738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r21 : Row := ⟨(n (-47766274311180953965270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r22 : Row := ⟨(n (-47766206894795307869442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
  checked_lin2 rows active0 b0w b0wq 170354719 x hx h (by decide)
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
  checked_lin2 rows active1 b0w b0wq 170354719 x hx h (by decide)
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
  checked_lin2 rows active2 b0w b0wq 170354719 x hx h (by decide)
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
  checked_lin2 rows active3 b0w b0wq 170354719 x hx h (by decide)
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
  checked_lin2 rows active4 b0w b0wq 340709437 x hx h (by decide)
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
  checked_lin2 rows active5 b0w b0wq 340709437 x hx h (by decide)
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
  checked_lin2 rows active6 b0w b0wq 340709437 x hx h (by decide)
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
  checked_lin2 rows active7 b0w b0wq 340709437 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,89461519201614600),(2,13012331192448974),(3,13012260566080574),(4,-64963842223437570),(5,89430420015065340),(7,23538879110212251),(8,2362548212891832),(9,5652795107199183),(10,17886084003013068),(11,17886084003013068),(12,8943042001506534),(14,17886084003013068),(19,15)]
private def b0wq : List (ℤ × Form) := [(89461519201614600,FlatWronskianRowTable.r0.form),(13012331192448974,FlatWronskianRowTable.r2.form),(13012260566080574,FlatWronskianRowTable.r3.form),(-64963842223437570,FlatWronskianRowTable.r4.form),(89430420015065340,FlatWronskianRowTable.r5.form),(23538879110212251,FlatWronskianRowTable.r7.form),(2362548212891832,FlatWronskianRowTable.r8.form),(5652795107199183,FlatWronskianRowTable.r9.form),(17886084003013068,FlatWronskianRowTable.r10.form),(17886084003013068,FlatWronskianRowTable.r11.form),(8943042001506534,FlatWronskianRowTable.r12.form),(17886084003013068,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 626778315270314780027 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,89461519201614600),(2,13012331192448974),(3,13012260566080574),(4,-64963842223437570),(5,89430420015065340),(7,23538879110212251),(8,2362548212891832),(9,5652795107199183),(10,17886084003013068),(11,17886084003013068),(12,8943042001506534),(14,17886084003013068),(19,15)]
private def b0wq : List (ℤ × Form) := [(89461519201614600,FlatWronskianRowTable.r0.form),(13012331192448974,FlatWronskianRowTable.r2.form),(13012260566080574,FlatWronskianRowTable.r3.form),(-64963842223437570,FlatWronskianRowTable.r4.form),(89430420015065340,FlatWronskianRowTable.r5.form),(23538879110212251,FlatWronskianRowTable.r7.form),(2362548212891832,FlatWronskianRowTable.r8.form),(5652795107199183,FlatWronskianRowTable.r9.form),(17886084003013068,FlatWronskianRowTable.r10.form),(17886084003013068,FlatWronskianRowTable.r11.form),(8943042001506534,FlatWronskianRowTable.r12.form),(17886084003013068,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 626778315270314780027 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,143138430722583360),(2,21697129079733652),(3,21697016077544212),(4,-103942147557500112),(5,143088672024104544),(8,2025278796996344),(9,20501792065529443),(10,31469281713220613),(11,25985536889375028),(12,12992768444687514),(15,1096748964769117),(17,25985536889375028),(19,24)]
private def b0wq : List (ℤ × Form) := [(143138430722583360,FlatWronskianRowTable.r0.form),(21697129079733652,FlatWronskianRowTable.r2.form),(21697016077544212,FlatWronskianRowTable.r3.form),(-103942147557500112,FlatWronskianRowTable.r4.form),(143088672024104544,FlatWronskianRowTable.r5.form),(2025278796996344,FlatWronskianRowTable.r8.form),(20501792065529443,FlatWronskianRowTable.r9.form),(31469281713220613,FlatWronskianRowTable.r10.form),(25985536889375028,FlatWronskianRowTable.r11.form),(12992768444687514,FlatWronskianRowTable.r12.form),(1096748964769117,FlatWronskianRowTable.r15.form),(25985536889375028,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 510556977527026702726 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,250492253764520880),(2,39066724854303008),(3,39066527100471488),(4,-181898758225625196),(5,250405176042182952),(8,1350739965205368),(9,35603948873484246),(10,55345430239328352),(11,42184442662098948),(12,21092221331049474),(16,3290246894307351),(17,45474689556406299),(19,42)]
private def b0wq : List (ℤ × Form) := [(250492253764520880,FlatWronskianRowTable.r0.form),(39066724854303008,FlatWronskianRowTable.r2.form),(39066527100471488,FlatWronskianRowTable.r3.form),(-181898758225625196,FlatWronskianRowTable.r4.form),(250405176042182952,FlatWronskianRowTable.r5.form),(1350739965205368,FlatWronskianRowTable.r8.form),(35603948873484246,FlatWronskianRowTable.r9.form),(55345430239328352,FlatWronskianRowTable.r10.form),(42184442662098948,FlatWronskianRowTable.r11.form),(21092221331049474,FlatWronskianRowTable.r12.form),(3290246894307351,FlatWronskianRowTable.r16.form),(45474689556406299,FlatWronskianRowTable.r17.form),(42,FlatWronskianRowTable.r19.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 278132188124453561192 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,89461510165972800),(2,13011513565033226),(3,13011377025378026),(4,-64963835662060440),(5,89430476895858510),(7,23538870141444369),(8,2362501834959483),(9,5652774762272667),(10,17886095379171702),(11,17886095379171702),(12,8943047689585851),(14,17886095379171702),(20,15)]
private def b0wq : List (ℤ × Form) := [(89461510165972800,FlatWronskianRowTable.r0.form),(13011513565033226,FlatWronskianRowTable.r2.form),(13011377025378026,FlatWronskianRowTable.r3.form),(-64963835662060440,FlatWronskianRowTable.r4.form),(89430476895858510,FlatWronskianRowTable.r5.form),(23538870141444369,FlatWronskianRowTable.r7.form),(2362501834959483,FlatWronskianRowTable.r8.form),(5652774762272667,FlatWronskianRowTable.r9.form),(17886095379171702,FlatWronskianRowTable.r10.form),(17886095379171702,FlatWronskianRowTable.r11.form),(8943047689585851,FlatWronskianRowTable.r12.form),(17886095379171702,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 627293956939622678063 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,89461510165972800),(2,13011513565033226),(3,13011377025378026),(4,-64963835662060440),(5,89430476895858510),(7,23538870141444369),(8,2362501834959483),(9,5652774762272667),(10,17886095379171702),(11,17886095379171702),(12,8943047689585851),(14,17886095379171702),(20,15)]
private def b0wq : List (ℤ × Form) := [(89461510165972800,FlatWronskianRowTable.r0.form),(13011513565033226,FlatWronskianRowTable.r2.form),(13011377025378026,FlatWronskianRowTable.r3.form),(-64963835662060440,FlatWronskianRowTable.r4.form),(89430476895858510,FlatWronskianRowTable.r5.form),(23538870141444369,FlatWronskianRowTable.r7.form),(2362501834959483,FlatWronskianRowTable.r8.form),(5652774762272667,FlatWronskianRowTable.r9.form),(17886095379171702,FlatWronskianRowTable.r10.form),(17886095379171702,FlatWronskianRowTable.r11.form),(8943047689585851,FlatWronskianRowTable.r12.form),(17886095379171702,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 627293956939622678063 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,17892302033194560),(2,2711978477250418),(3,2711951169319378),(4,-12992767132412088),(5,17886095379171702),(8,253148838504351),(9,2562718256579442),(10,3933665309626602),(11,3248191783103022),(12,1624095891551511),(15,137094705304716),(17,3248191783103022),(20,3)]
private def b0wq : List (ℤ × Form) := [(17892302033194560,FlatWronskianRowTable.r0.form),(2711978477250418,FlatWronskianRowTable.r2.form),(2711951169319378,FlatWronskianRowTable.r3.form),(-12992767132412088,FlatWronskianRowTable.r4.form),(17886095379171702,FlatWronskianRowTable.r5.form),(253148838504351,FlatWronskianRowTable.r8.form),(2562718256579442,FlatWronskianRowTable.r9.form),(3933665309626602,FlatWronskianRowTable.r10.form),(3248191783103022,FlatWronskianRowTable.r11.form),(1624095891551511,FlatWronskianRowTable.r12.form),(137094705304716,FlatWronskianRowTable.r15.form),(3248191783103022,FlatWronskianRowTable.r17.form),(3,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 63922263653893329388 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,125246114232361920),(2,19532228161971790),(3,19532037006454510),(4,-90949369926884616),(5,125202667654201914),(8,675284227092729),(9,17801933090751378),(10,27672751872690930),(11,21092206018064562),(12,10546103009032281),(16,1645136463656592),(17,22737342481721154),(20,21)]
private def b0wq : List (ℤ × Form) := [(125246114232361920,FlatWronskianRowTable.r0.form),(19532228161971790,FlatWronskianRowTable.r2.form),(19532037006454510,FlatWronskianRowTable.r3.form),(-90949369926884616,FlatWronskianRowTable.r4.form),(125202667654201914,FlatWronskianRowTable.r5.form),(675284227092729,FlatWronskianRowTable.r8.form),(17801933090751378,FlatWronskianRowTable.r9.form),(27672751872690930,FlatWronskianRowTable.r10.form),(21092206018064562,FlatWronskianRowTable.r11.form),(10546103009032281,FlatWronskianRowTable.r12.form),(1645136463656592,FlatWronskianRowTable.r16.form),(22737342481721154,FlatWronskianRowTable.r17.form),(21,FlatWronskianRowTable.r20.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 139782149954786860444 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,35784607662753480),(2,5204932474377134),(3,5204904223829774),(4,-25985536876382202),(5,35772167988140010),(7,9415551639377100),(8,945019284684195),(9,2261118041749098),(10,7154433597628002),(11,7154433597628002),(12,3577216798814001),(14,7154433597628002),(21,3)]
private def b0wq : List (ℤ × Form) := [(35784607662753480,FlatWronskianRowTable.r0.form),(5204932474377134,FlatWronskianRowTable.r2.form),(5204904223829774,FlatWronskianRowTable.r3.form),(-25985536876382202,FlatWronskianRowTable.r4.form),(35772167988140010,FlatWronskianRowTable.r5.form),(9415551639377100,FlatWronskianRowTable.r7.form),(945019284684195,FlatWronskianRowTable.r8.form),(2261118041749098,FlatWronskianRowTable.r9.form),(7154433597628002,FlatWronskianRowTable.r10.form),(7154433597628002,FlatWronskianRowTable.r11.form),(3577216798814001,FlatWronskianRowTable.r12.form),(7154433597628002,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 250711325982590477900 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,35784607662753480),(2,5204932474377134),(3,5204904223829774),(4,-25985536876382202),(5,35772167988140010),(7,9415551639377100),(8,945019284684195),(9,2261118041749098),(10,7154433597628002),(11,7154433597628002),(12,3577216798814001),(14,7154433597628002),(21,3)]
private def b0wq : List (ℤ × Form) := [(35784607662753480,FlatWronskianRowTable.r0.form),(5204932474377134,FlatWronskianRowTable.r2.form),(5204904223829774,FlatWronskianRowTable.r3.form),(-25985536876382202,FlatWronskianRowTable.r4.form),(35772167988140010,FlatWronskianRowTable.r5.form),(9415551639377100,FlatWronskianRowTable.r7.form),(945019284684195,FlatWronskianRowTable.r8.form),(2261118041749098,FlatWronskianRowTable.r9.form),(7154433597628002,FlatWronskianRowTable.r10.form),(7154433597628002,FlatWronskianRowTable.r11.form),(3577216798814001,FlatWronskianRowTable.r12.form),(7154433597628002,FlatWronskianRowTable.r14.form),(3,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 250711325982590477900 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,286276861302027840),(2,43394258137770276),(3,43394032133391396),(4,-207884295011057616),(5,286177343905120080),(8,4050557591967152),(9,41003584110556879),(10,62938563394971929),(11,51971073752764404),(12,25985536876382202),(15,2193497928441505),(17,51971073752764404),(21,24)]
private def b0wq : List (ℤ × Form) := [(286276861302027840,FlatWronskianRowTable.r0.form),(43394258137770276,FlatWronskianRowTable.r2.form),(43394032133391396,FlatWronskianRowTable.r3.form),(-207884295011057616,FlatWronskianRowTable.r4.form),(286177343905120080,FlatWronskianRowTable.r5.form),(4050557591967152,FlatWronskianRowTable.r8.form),(41003584110556879,FlatWronskianRowTable.r9.form),(62938563394971929,FlatWronskianRowTable.r10.form),(51971073752764404,FlatWronskianRowTable.r11.form),(25985536876382202,FlatWronskianRowTable.r12.form),(2193497928441505,FlatWronskianRowTable.r15.form),(51971073752764404,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 1021113954542049298350 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,71569215325506960),(2,11161921381362784),(3,11161864880268064),(4,-51971073752764404),(5,71544335976280020),(8,385925704151358),(9,10172556815909166),(10,15812980060473036),(11,12052697897430456),(12,6026348948715228),(16,940070540760645),(17,12992768438191101),(21,6)]
private def b0wq : List (ℤ × Form) := [(71569215325506960,FlatWronskianRowTable.r0.form),(11161921381362784,FlatWronskianRowTable.r2.form),(11161864880268064,FlatWronskianRowTable.r3.form),(-51971073752764404,FlatWronskianRowTable.r4.form),(71544335976280020,FlatWronskianRowTable.r5.form),(385925704151358,FlatWronskianRowTable.r8.form),(10172556815909166,FlatWronskianRowTable.r9.form),(15812980060473036,FlatWronskianRowTable.r10.form),(12052697897430456,FlatWronskianRowTable.r11.form),(6026348948715228,FlatWronskianRowTable.r12.form),(940070540760645,FlatWronskianRowTable.r16.form),(12992768438191101,FlatWronskianRowTable.r17.form),(6,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 79466339424033036580 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,178923020242483800),(2,26023027117054174),(3,26022754037743774),(4,-129927671259156750),(5,178860953702286390),(7,47077740259349736),(8,4725003667556277),(9,11305549518892458),(10,35772190740457278),(11,35772190740457278),(12,17886095370228639),(14,35772190740457278),(22,15)]
private def b0wq : List (ℤ × Form) := [(178923020242483800,FlatWronskianRowTable.r0.form),(26023027117054174,FlatWronskianRowTable.r2.form),(26022754037743774,FlatWronskianRowTable.r3.form),(-129927671259156750,FlatWronskianRowTable.r4.form),(178860953702286390,FlatWronskianRowTable.r5.form),(47077740259349736,FlatWronskianRowTable.r7.form),(4725003667556277,FlatWronskianRowTable.r8.form),(11305549518892458,FlatWronskianRowTable.r9.form),(35772190740457278,FlatWronskianRowTable.r10.form),(35772190740457278,FlatWronskianRowTable.r11.form),(17886095370228639,FlatWronskianRowTable.r12.form),(35772190740457278,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 1254587913251568185572 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,178923020242483800),(2,26023027117054174),(3,26022754037743774),(4,-129927671259156750),(5,178860953702286390),(7,47077740259349736),(8,4725003667556277),(9,11305549518892458),(10,35772190740457278),(11,35772190740457278),(12,17886095370228639),(14,35772190740457278),(22,15)]
private def b0wq : List (ℤ × Form) := [(178923020242483800,FlatWronskianRowTable.r0.form),(26023027117054174,FlatWronskianRowTable.r2.form),(26022754037743774,FlatWronskianRowTable.r3.form),(-129927671259156750,FlatWronskianRowTable.r4.form),(178860953702286390,FlatWronskianRowTable.r5.form),(47077740259349736,FlatWronskianRowTable.r7.form),(4725003667556277,FlatWronskianRowTable.r8.form),(11305549518892458,FlatWronskianRowTable.r9.form),(35772190740457278,FlatWronskianRowTable.r10.form),(35772190740457278,FlatWronskianRowTable.r11.form),(17886095370228639,FlatWronskianRowTable.r12.form),(35772190740457278,FlatWronskianRowTable.r14.form),(15,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 1254587913251568185572 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,286276832387974080),(2,43391655614309660),(3,43391218687413020),(4,-207884274014650800),(5,286177525923658224),(8,4050381414044080),(9,41003492084769065),(10,62938644922556335),(11,51971068503662700),(12,25985534251831350),(15,2193515283778727),(17,51971068503662700),(22,24)]
private def b0wq : List (ℤ × Form) := [(286276832387974080,FlatWronskianRowTable.r0.form),(43391655614309660,FlatWronskianRowTable.r2.form),(43391218687413020,FlatWronskianRowTable.r3.form),(-207884274014650800,FlatWronskianRowTable.r4.form),(286177525923658224,FlatWronskianRowTable.r5.form),(4050381414044080,FlatWronskianRowTable.r8.form),(41003492084769065,FlatWronskianRowTable.r9.form),(62938644922556335,FlatWronskianRowTable.r10.form),(51971068503662700,FlatWronskianRowTable.r11.form),(25985534251831350,FlatWronskianRowTable.r12.form),(2193515283778727,FlatWronskianRowTable.r15.form),(51971068503662700,FlatWronskianRowTable.r17.form),(24,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 1022756217950289163106 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,500984456678954640),(2,78128912608820632),(3,78128147986751512),(4,-363797479525638900),(5,500810670366401892),(8,2701136907019686),(9,71207732327401182),(10,110691007435418268),(11,84368824030073544),(12,42184412015036772),(16,6580545851336181),(17,90949369881409725),(22,42)]
private def b0wq : List (ℤ × Form) := [(500984456678954640,FlatWronskianRowTable.r0.form),(78128912608820632,FlatWronskianRowTable.r2.form),(78128147986751512,FlatWronskianRowTable.r3.form),(-363797479525638900,FlatWronskianRowTable.r4.form),(500810670366401892,FlatWronskianRowTable.r5.form),(2701136907019686,FlatWronskianRowTable.r8.form),(71207732327401182,FlatWronskianRowTable.r9.form),(110691007435418268,FlatWronskianRowTable.r10.form),(84368824030073544,FlatWronskianRowTable.r11.form),(42184412015036772,FlatWronskianRowTable.r12.form),(6580545851336181,FlatWronskianRowTable.r16.form),(90949369881409725,FlatWronskianRowTable.r17.form),(42,FlatWronskianRowTable.r22.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 559128599538471575452 x hx h (by decide)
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (36773 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433613 : ℚ))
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
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 12)) + ((2 : ℚ) * (x 6))) ≤ ((x 11) + ((2 : ℚ) * (x 3))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.flatWronskian.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((210927319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((216170194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(23883137167532067343652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(23883103459339244295738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(47766274311180953965270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(47766206894795307869442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
