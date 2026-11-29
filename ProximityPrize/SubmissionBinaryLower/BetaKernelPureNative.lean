import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace PureSquareRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z)))), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) (n 1 z z) z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n (-1) z z)))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r3 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))), .le⟩
def r4 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) z) (n 0 z (n 10485760 z z))) (n 0 (n 0 z (n (-1048576) z z)) z)) (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) (n 0 (n 0 z (n 1048576 z z)) (n 0 z (n 8388608 z (n (-4194304) z z)))))), .le⟩
def r5 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z), .le⟩
def r6 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r7 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z), .le⟩
def r8 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 1 z z) z) (n 0 z (n 0 z (n (-2097152) z z)))), .eq⟩
def r10 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2097152) z z) z) z) z) (n 0 (n 1 z z) z)), .eq⟩
def r11 : Row := ⟨(n 0 (n 1 z z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1048575) z z)))))), .eq⟩
def r12 : Row := ⟨(n (-1069545) (n 1 (n 0 z (n 0 (n 2097152 z z) z)) (n 0 z (n 0 (n (-6291456) z z) z))) (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 0 z (n 0 (n (-10485760) z z) z)))), .le⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 1 z z)), .le⟩
def r14 : Row := ⟨(n 57671610 (n (-19) (n (-14) (n 0 (n 8388608 z z) z) z) (n (-10) (n 0 (n 71303168 (n (-10485760) z z) z) z) (n 0 (n 31457280 z z) z))) (n 15 (n (-10) (n 0 (n 33554432 (n (-6291456) z z) z) z) (n 0 (n 10485760 z z) z)) (n (-10) (n 0 (n 0 (n (-10485760) z z) z) z) (n 8388608 (n 52428800 z z) z)))), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n (-1) z z) z) z), .le⟩
def r16 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r17 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r18 : Row := ⟨(n 0 (n 0 (n (-1) (n 1 z z) z) z) (n 0 (n (-1) z z) z)), .eq⟩
def r19 : Row := ⟨(n 5242874 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .eq⟩
def r20 : Row := ⟨(n (-1048576) (n 0 (n 0 (n 4 z z) z) z) (n 0 (n 0 (n 3 z z) z) z)), .lt⟩
def r21 : Row := ⟨(n (-20999) (n 0 (n 6 z z) (n 0 (n (-3) z z) z)) (n 0 (n 3 z z) z)), .le⟩
def r22 : Row := ⟨(n (-59999) (n 0 z (n 6 (n 1 z z) z)) (n 0 z (n 2 z z))), .le⟩
def r23 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z)) (n 0 z (n 0 (n 1 z z) z))), .eq⟩
def r24 : Row := ⟨(n 2097152 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n 0 z (n (-2097152) z z)) z))), .eq⟩
def r25 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 4194304 z z) z) (n (-5242880) z z)) z) z) (n 0 (n 0 (n 0 z (n (-2097152) z z)) (n 1 z z)) (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r26 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 (n 0 z (n 2 z z)) (n 0 (n (-1) z z) z))), .eq⟩
def r27 : Row := ⟨(n 2097152 (n 0 (n 0 (n 0 z (n (-1048576) z z)) (n 0 z (n (-2097152) z z))) (n 0 z (n 1 z z))) (n 0 z (n 0 z (n 0 z (n (-2097152) z z))))), .eq⟩
def r28 : Row := ⟨(n 0 (n 0 (n (-4) (n (-9) z z) z) (n 27 z (n (-10) z z))) (n 0 z (n 0 (n 3 z z) z))), .le⟩
def r29 : Row := ⟨(n 1201747786 (n 0 (n (-3354) z z) (n 0 (n 184 z z) z)) (n (-4953) (n (-3354) z z) (n (-3354) z z))), .lt⟩
def r30 : Row := ⟨(n 1201747787 (n 0 (n (-3354) z z) (n 0 (n 184 z z) z)) (n (-4952) (n (-3354) (n (-1) z z) z) (n (-3354) z z))), .lt⟩
def r31 : Row := ⟨(n (-343726864050) (n 0 (n 3062315 z z) (n (-1548125) (n 1644 z z) z)) (n (-169801) (n 1531030 (n 1363823 z z) z) (n 19 z z))), .le⟩
end PureSquareRowTable
namespace pureSquare
open PureSquareRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 29) || [29].contains i
def active1 (i : ℕ) : Bool := (i < 29) || [30].contains i
def active2 (i : ℕ) : Bool := (i < 29) || [31].contains i
def active (branch : Fin 3) : ℕ → Bool := ![active0, active1, active2] branch
def Satisfies (branch : Fin 3) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 29
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,342777397248),(1,93484744704),(2,62323163136),(3,62323163136),(5,560908468224),(6,155807907840),(8,93484744704),(9,-148590),(10,-148590)]
private def b0wq : List (ℤ × Form) := [(342777397248,PureSquareRowTable.r0.form),(93484744704,PureSquareRowTable.r1.form),(62323163136,PureSquareRowTable.r2.form),(62323163136,PureSquareRowTable.r3.form),(560908468224,PureSquareRowTable.r5.form),(155807907840,PureSquareRowTable.r6.form),(93484744704,PureSquareRowTable.r8.form),(-148590,PureSquareRowTable.r9.form),(-148590,PureSquareRowTable.r10.form)]
private theorem b0w_scan_active0 : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active0 : valid rows active0 b0w = true := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active0 b0w b0wq b0w_scan_active0).2
private def b1w : Weights := [(12,74295),(14,14859),(15,111306),(16,826182),(17,25404),(18,-277368),(19,-208026),(20,69342),(21,56914),(22,162462)]
private def b1wq : List (ℤ × Form) := [(74295,PureSquareRowTable.r12.form),(14859,PureSquareRowTable.r14.form),(111306,PureSquareRowTable.r15.form),(826182,PureSquareRowTable.r16.form),(25404,PureSquareRowTable.r17.form),(-277368,PureSquareRowTable.r18.form),(-208026,PureSquareRowTable.r19.form),(69342,PureSquareRowTable.r20.form),(56914,PureSquareRowTable.r21.form),(162462,PureSquareRowTable.r22.form)]
private theorem b1w_scan_active0 : scanOk active0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active0 : valid rows active0 b1w = true := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active0 b1w b1wq b1w_scan_active0).2
private def b2w : Weights := [(29,45)]
private def b2wq : List (ℤ × Form) := [(45,PureSquareRowTable.r29.form)]
private theorem b2w_scan_active0 : scanOk active0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active0 : valid rows active0 b2w = true := (scan_valid_pairs rows active0 b2w b2wq b2w_scan_active0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active0 b2w b2wq b2w_scan_active0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    29496493 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active0, b1w_valid_active0, b2w_valid_active0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,1028124573696),(1,280397611008),(2,186931740672),(3,186931740672),(5,1682385666048),(6,467329351680),(8,280397611008),(9,-445680),(10,-445680)]
private def b0wq : List (ℤ × Form) := [(1028124573696,PureSquareRowTable.r0.form),(280397611008,PureSquareRowTable.r1.form),(186931740672,PureSquareRowTable.r2.form),(186931740672,PureSquareRowTable.r3.form),(1682385666048,PureSquareRowTable.r5.form),(467329351680,PureSquareRowTable.r6.form),(280397611008,PureSquareRowTable.r8.form),(-445680,PureSquareRowTable.r9.form),(-445680,PureSquareRowTable.r10.form)]
private theorem b0w_scan_active1 : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active1 : valid rows active1 b0w = true := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active1 b0w b0wq b0w_scan_active1).2
private def b1w : Weights := [(12,222840),(14,44568),(15,333762),(16,2477484),(17,75918),(18,-832116),(19,-623952),(20,208029),(21,170678),(22,487194)]
private def b1wq : List (ℤ × Form) := [(222840,PureSquareRowTable.r12.form),(44568,PureSquareRowTable.r14.form),(333762,PureSquareRowTable.r15.form),(2477484,PureSquareRowTable.r16.form),(75918,PureSquareRowTable.r17.form),(-832116,PureSquareRowTable.r18.form),(-623952,PureSquareRowTable.r19.form),(208029,PureSquareRowTable.r20.form),(170678,PureSquareRowTable.r21.form),(487194,PureSquareRowTable.r22.form)]
private theorem b1w_scan_active1 : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active1 : valid rows active1 b1w = true := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active1 b1w b1wq b1w_scan_active1).2
private def b2w : Weights := [(30,135)]
private def b2wq : List (ℤ × Form) := [(135,PureSquareRowTable.r30.form)]
private theorem b2w_scan_active1 : scanOk active1 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active1 : valid rows active1 b2w = true := (scan_valid_pairs rows active1 b2w b2wq b2w_scan_active1).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active1 b2w b2wq b2w_scan_active1).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    80276741 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active1, b1w_valid_active1, b2w_valid_active1⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(4,8580424213350),(7,35714552354045952),(11,-34321729585152)]
private def b0wq : List (ℤ × Form) := [(8580424213350,PureSquareRowTable.r4.form),(35714552354045952,PureSquareRowTable.r7.form),(-34321729585152,PureSquareRowTable.r11.form)]
private theorem b0w_scan_active2 : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active2 : valid rows active2 b0w = true := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active2 b0w b0wq b0w_scan_active2).2
private def b1w : Weights := [(13,4273182081024),(15,21457477818495),(16,77121314560419),(17,82287804054),(18,38611908960075),(19,-34321729585152),(21,27425813785),(22,40904826699),(23,-8580424213350)]
private def b1wq : List (ℤ × Form) := [(4273182081024,PureSquareRowTable.r13.form),(21457477818495,PureSquareRowTable.r15.form),(77121314560419,PureSquareRowTable.r16.form),(82287804054,PureSquareRowTable.r17.form),(38611908960075,PureSquareRowTable.r18.form),(-34321729585152,PureSquareRowTable.r19.form),(27425813785,PureSquareRowTable.r21.form),(40904826699,PureSquareRowTable.r22.form),(-8580424213350,PureSquareRowTable.r23.form)]
private theorem b1w_scan_active2 : scanOk active2 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active2 : valid rows active2 b1w = true := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active2 b1w b1wq b1w_scan_active2).2
private def b2w : Weights := [(24,4290212106675),(25,-8580424213350),(26,4290212106675),(27,42902121066750),(28,4290212106675),(31,25165824)]
private def b2wq : List (ℤ × Form) := [(4290212106675,PureSquareRowTable.r24.form),(-8580424213350,PureSquareRowTable.r25.form),(4290212106675,PureSquareRowTable.r26.form),(42902121066750,PureSquareRowTable.r27.form),(4290212106675,PureSquareRowTable.r28.form),(25165824,PureSquareRowTable.r31.form)]
private theorem b2w_scan_active2 : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active2 : valid rows active2 b2w = true := (scan_valid_pairs rows active2 b2w b2wq b2w_scan_active2).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active2 b2w b2wq b2w_scan_active2).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    343932587189062786 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active2, b1w_valid_active2, b2w_valid_active2⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case2
theorem infeasible (branch : Fin 3) (x : ℕ → ℚ) (hx : x 0 = 1)
    (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0.infeasible x hx h
  · exact case1.infeasible x hx h
  · exact case2.infeasible x hx h
end pureSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
