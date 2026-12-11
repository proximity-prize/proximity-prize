import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaNonzeroCross
section Merged_BetaKernelAlphaNonzeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaNonzeroCrossRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 524288 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 4 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 1048576 (n 0 (n (-6) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-2) z z) (n (-2) z z)))), .le⟩
def r17 : Row := ⟨(n 2097152 (n 0 (n (-14) z (n (-2) (n (-1) z z) z)) (n 0 z (n 2 z z))) (n 0 z (n 16 (n (-4) (n (-1) z z) z) (n 0 (n 2 z z) z)))), .le⟩
def r18 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r22 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r23 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r24 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r27 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r28 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r29 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r30 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
def r31 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
end AlphaNonzeroCrossRowTable
namespace alphaNonzeroCross
open AlphaNonzeroCrossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19,20,21,31].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,19,20,22,31].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [18,19,21,23,31].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [18,19,22,23,31].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [18,19,21,24,31].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [18,19,22,24,31].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [18,20,21,25,31].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [18,20,22,25,31].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [18,21,23,25,31].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [18,22,23,25,31].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [18,21,24,25,31].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [18,22,24,25,31].contains i
def active12 (i : ℕ) : Bool := (i < 18) || [19,20,21,26,31].contains i
def active13 (i : ℕ) : Bool := (i < 18) || [19,20,22,26,31].contains i
def active14 (i : ℕ) : Bool := (i < 18) || [19,21,23,26,31].contains i
def active15 (i : ℕ) : Bool := (i < 18) || [19,22,23,26,31].contains i
def active16 (i : ℕ) : Bool := (i < 18) || [19,21,24,26,31].contains i
def active17 (i : ℕ) : Bool := (i < 18) || [19,22,24,26,31].contains i
def active18 (i : ℕ) : Bool := (i < 18) || [20,21,25,26,31].contains i
def active19 (i : ℕ) : Bool := (i < 18) || [20,22,25,26,31].contains i
def active20 (i : ℕ) : Bool := (i < 18) || [21,23,25,26,31].contains i
def active21 (i : ℕ) : Bool := (i < 18) || [22,23,25,26,31].contains i
def active22 (i : ℕ) : Bool := (i < 18) || [21,24,25,26,31].contains i
def active23 (i : ℕ) : Bool := (i < 18) || [22,24,25,26,31].contains i
def active24 (i : ℕ) : Bool := (i < 18) || [19,20,21,27,31].contains i
def active25 (i : ℕ) : Bool := (i < 18) || [19,20,22,27,31].contains i
def active26 (i : ℕ) : Bool := (i < 18) || [19,21,23,27,31].contains i
def active27 (i : ℕ) : Bool := (i < 18) || [19,22,23,27,31].contains i
def active28 (i : ℕ) : Bool := (i < 18) || [19,21,24,27,31].contains i
def active29 (i : ℕ) : Bool := (i < 18) || [19,22,24,27,31].contains i
def active30 (i : ℕ) : Bool := (i < 18) || [20,21,25,27,31].contains i
def active31 (i : ℕ) : Bool := (i < 18) || [20,22,25,27,31].contains i
def active32 (i : ℕ) : Bool := (i < 18) || [21,23,25,27,31].contains i
def active33 (i : ℕ) : Bool := (i < 18) || [22,23,25,27,31].contains i
def active34 (i : ℕ) : Bool := (i < 18) || [21,24,25,27,31].contains i
def active35 (i : ℕ) : Bool := (i < 18) || [22,24,25,27,31].contains i
def active36 (i : ℕ) : Bool := (i < 18) || [19,20,21,28,31].contains i
def active37 (i : ℕ) : Bool := (i < 18) || [19,20,22,28,31].contains i
def active38 (i : ℕ) : Bool := (i < 18) || [19,21,23,28,31].contains i
def active39 (i : ℕ) : Bool := (i < 18) || [19,22,23,28,31].contains i
def active40 (i : ℕ) : Bool := (i < 18) || [19,21,24,28,31].contains i
def active41 (i : ℕ) : Bool := (i < 18) || [19,22,24,28,31].contains i
def active42 (i : ℕ) : Bool := (i < 18) || [20,21,25,28,31].contains i
def active43 (i : ℕ) : Bool := (i < 18) || [20,22,25,28,31].contains i
def active44 (i : ℕ) : Bool := (i < 18) || [21,23,25,28,31].contains i
def active45 (i : ℕ) : Bool := (i < 18) || [22,23,25,28,31].contains i
def active46 (i : ℕ) : Bool := (i < 18) || [21,24,25,28,31].contains i
def active47 (i : ℕ) : Bool := (i < 18) || [22,24,25,28,31].contains i
def active48 (i : ℕ) : Bool := (i < 18) || [19,20,21,29,31].contains i
def active49 (i : ℕ) : Bool := (i < 18) || [19,20,22,29,31].contains i
def active50 (i : ℕ) : Bool := (i < 18) || [19,21,23,29,31].contains i
def active51 (i : ℕ) : Bool := (i < 18) || [19,22,23,29,31].contains i
def active52 (i : ℕ) : Bool := (i < 18) || [19,21,24,29,31].contains i
def active53 (i : ℕ) : Bool := (i < 18) || [19,22,24,29,31].contains i
def active54 (i : ℕ) : Bool := (i < 18) || [20,21,25,29,31].contains i
def active55 (i : ℕ) : Bool := (i < 18) || [20,22,25,29,31].contains i
def active56 (i : ℕ) : Bool := (i < 18) || [21,23,25,29,31].contains i
def active57 (i : ℕ) : Bool := (i < 18) || [22,23,25,29,31].contains i
def active58 (i : ℕ) : Bool := (i < 18) || [21,24,25,29,31].contains i
def active59 (i : ℕ) : Bool := (i < 18) || [22,24,25,29,31].contains i
def active60 (i : ℕ) : Bool := (i < 18) || [19,20,21,30,31].contains i
def active61 (i : ℕ) : Bool := (i < 18) || [19,20,22,30,31].contains i
def active62 (i : ℕ) : Bool := (i < 18) || [19,21,23,30,31].contains i
def active63 (i : ℕ) : Bool := (i < 18) || [19,22,23,30,31].contains i
def active64 (i : ℕ) : Bool := (i < 18) || [19,21,24,30,31].contains i
def active65 (i : ℕ) : Bool := (i < 18) || [19,22,24,30,31].contains i
def active66 (i : ℕ) : Bool := (i < 18) || [20,21,25,30,31].contains i
def active67 (i : ℕ) : Bool := (i < 18) || [20,22,25,30,31].contains i
def active68 (i : ℕ) : Bool := (i < 18) || [21,23,25,30,31].contains i
def active69 (i : ℕ) : Bool := (i < 18) || [22,23,25,30,31].contains i
def active70 (i : ℕ) : Bool := (i < 18) || [21,24,25,30,31].contains i
def active71 (i : ℕ) : Bool := (i < 18) || [22,24,25,30,31].contains i
def active (branch : Fin 72) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47, active48, active49, active50, active51, active52, active53, active54, active55, active56, active57, active58, active59, active60, active61, active62, active63, active64, active65, active66, active67, active68, active69, active70, active71] branch
def Satisfies (branch : Fin 72) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,25),(10,200),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(20,25),(31,25)]
private def b0wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r9.form),(200,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(25,AlphaNonzeroCrossRowTable.r20.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,25),(10,200),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(20,25),(31,25)]
private def b1wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r9.form),(200,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(25,AlphaNonzeroCrossRowTable.r20.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(8,25),(9,25),(10,100),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(23,100),(31,25)]
private def b2wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r8.form),(25,AlphaNonzeroCrossRowTable.r9.form),(100,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(100,AlphaNonzeroCrossRowTable.r23.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(8,25),(9,25),(10,100),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(23,100),(31,25)]
private def b3wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r8.form),(25,AlphaNonzeroCrossRowTable.r9.form),(100,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(100,AlphaNonzeroCrossRowTable.r23.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,50),(10,150),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(24,25),(31,25)]
private def b4wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(50,AlphaNonzeroCrossRowTable.r9.form),(150,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(25,AlphaNonzeroCrossRowTable.r24.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,50),(10,150),(11,200),(14,100),(15,25),(17,50),(18,1),(19,100),(24,25),(31,25)]
private def b5wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(50,AlphaNonzeroCrossRowTable.r9.form),(150,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r19.form),(25,AlphaNonzeroCrossRowTable.r24.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 80307374 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,25),(10,50),(11,200),(12,50),(14,100),(15,25),(17,50),(18,1),(20,25),(25,100),(31,25)]
private def b6wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r9.form),(50,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(50,AlphaNonzeroCrossRowTable.r12.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(25,AlphaNonzeroCrossRowTable.r20.form),(100,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 80307324 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,25),(10,50),(11,200),(12,50),(14,100),(15,25),(17,50),(18,1),(20,25),(25,100),(31,25)]
private def b7wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(25,AlphaNonzeroCrossRowTable.r9.form),(50,AlphaNonzeroCrossRowTable.r10.form),(200,AlphaNonzeroCrossRowTable.r11.form),(50,AlphaNonzeroCrossRowTable.r12.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(25,AlphaNonzeroCrossRowTable.r20.form),(100,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 80307324 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(2,59200),(4,2400),(6,-2400),(7,3250),(8,125),(9,25),(11,1200),(12,300),(13,-100),(14,500),(15,125),(16,100),(17,250),(18,6),(21,100),(23,500),(25,500),(31,25)]
private def b8wq : List (ℤ × Form) := [(59200,AlphaNonzeroCrossRowTable.r2.form),(2400,AlphaNonzeroCrossRowTable.r4.form),(-2400,AlphaNonzeroCrossRowTable.r6.form),(3250,AlphaNonzeroCrossRowTable.r7.form),(125,AlphaNonzeroCrossRowTable.r8.form),(25,AlphaNonzeroCrossRowTable.r9.form),(1200,AlphaNonzeroCrossRowTable.r11.form),(300,AlphaNonzeroCrossRowTable.r12.form),(-100,AlphaNonzeroCrossRowTable.r13.form),(500,AlphaNonzeroCrossRowTable.r14.form),(125,AlphaNonzeroCrossRowTable.r15.form),(100,AlphaNonzeroCrossRowTable.r16.form),(250,AlphaNonzeroCrossRowTable.r17.form),(6,AlphaNonzeroCrossRowTable.r18.form),(100,AlphaNonzeroCrossRowTable.r21.form),(500,AlphaNonzeroCrossRowTable.r23.form),(500,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 451087519 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(2,59200),(4,2400),(6,-2400),(7,3250),(8,125),(9,125),(11,1200),(12,250),(13,-100),(14,500),(15,125),(16,100),(17,250),(18,6),(22,50),(23,500),(25,500),(31,25)]
private def b9wq : List (ℤ × Form) := [(59200,AlphaNonzeroCrossRowTable.r2.form),(2400,AlphaNonzeroCrossRowTable.r4.form),(-2400,AlphaNonzeroCrossRowTable.r6.form),(3250,AlphaNonzeroCrossRowTable.r7.form),(125,AlphaNonzeroCrossRowTable.r8.form),(125,AlphaNonzeroCrossRowTable.r9.form),(1200,AlphaNonzeroCrossRowTable.r11.form),(250,AlphaNonzeroCrossRowTable.r12.form),(-100,AlphaNonzeroCrossRowTable.r13.form),(500,AlphaNonzeroCrossRowTable.r14.form),(125,AlphaNonzeroCrossRowTable.r15.form),(100,AlphaNonzeroCrossRowTable.r16.form),(250,AlphaNonzeroCrossRowTable.r17.form),(6,AlphaNonzeroCrossRowTable.r18.form),(50,AlphaNonzeroCrossRowTable.r22.form),(500,AlphaNonzeroCrossRowTable.r23.form),(500,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 451087519 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,50),(11,200),(12,50),(14,100),(15,25),(17,50),(18,1),(24,25),(25,100),(31,25)]
private def b10wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(50,AlphaNonzeroCrossRowTable.r9.form),(200,AlphaNonzeroCrossRowTable.r11.form),(50,AlphaNonzeroCrossRowTable.r12.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(25,AlphaNonzeroCrossRowTable.r24.form),(100,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 80307324 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(2,10000),(4,400),(6,-400),(7,550),(9,50),(11,200),(12,50),(14,100),(15,25),(17,50),(18,1),(24,25),(25,100),(31,25)]
private def b11wq : List (ℤ × Form) := [(10000,AlphaNonzeroCrossRowTable.r2.form),(400,AlphaNonzeroCrossRowTable.r4.form),(-400,AlphaNonzeroCrossRowTable.r6.form),(550,AlphaNonzeroCrossRowTable.r7.form),(50,AlphaNonzeroCrossRowTable.r9.form),(200,AlphaNonzeroCrossRowTable.r11.form),(50,AlphaNonzeroCrossRowTable.r12.form),(100,AlphaNonzeroCrossRowTable.r14.form),(25,AlphaNonzeroCrossRowTable.r15.form),(50,AlphaNonzeroCrossRowTable.r17.form),(1,AlphaNonzeroCrossRowTable.r18.form),(25,AlphaNonzeroCrossRowTable.r24.form),(100,AlphaNonzeroCrossRowTable.r25.form),(25,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 80307324 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,199),(10,1592),(11,1592),(14,796),(15,199),(17,398),(19,796),(20,199),(26,8),(31,199)]
private def b12wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r9.form),(1592,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(199,AlphaNonzeroCrossRowTable.r20.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,199),(10,1592),(11,1592),(14,796),(15,199),(17,398),(19,796),(20,199),(26,8),(31,199)]
private def b13wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r9.form),(1592,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(199,AlphaNonzeroCrossRowTable.r20.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(8,199),(9,199),(10,796),(11,1592),(14,796),(15,199),(17,398),(19,796),(23,796),(26,8),(31,199)]
private def b14wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r8.form),(199,AlphaNonzeroCrossRowTable.r9.form),(796,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(796,AlphaNonzeroCrossRowTable.r23.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(8,199),(9,199),(10,796),(11,1592),(14,796),(15,199),(17,398),(19,796),(23,796),(26,8),(31,199)]
private def b15wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r8.form),(199,AlphaNonzeroCrossRowTable.r9.form),(796,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(796,AlphaNonzeroCrossRowTable.r23.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,398),(10,1194),(11,1592),(14,796),(15,199),(17,398),(19,796),(24,199),(26,8),(31,199)]
private def b16wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(398,AlphaNonzeroCrossRowTable.r9.form),(1194,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(199,AlphaNonzeroCrossRowTable.r24.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,398),(10,1194),(11,1592),(14,796),(15,199),(17,398),(19,796),(24,199),(26,8),(31,199)]
private def b17wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(398,AlphaNonzeroCrossRowTable.r9.form),(1194,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r19.form),(199,AlphaNonzeroCrossRowTable.r24.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 642235823 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,199),(10,398),(11,1592),(12,398),(14,796),(15,199),(17,398),(20,199),(25,796),(26,8),(31,199)]
private def b18wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r9.form),(398,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(398,AlphaNonzeroCrossRowTable.r12.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(199,AlphaNonzeroCrossRowTable.r20.form),(796,AlphaNonzeroCrossRowTable.r25.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 642235425 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,199),(10,398),(11,1592),(12,398),(14,796),(15,199),(17,398),(20,199),(25,796),(26,8),(31,199)]
private def b19wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(199,AlphaNonzeroCrossRowTable.r9.form),(398,AlphaNonzeroCrossRowTable.r10.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(398,AlphaNonzeroCrossRowTable.r12.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(199,AlphaNonzeroCrossRowTable.r20.form),(796,AlphaNonzeroCrossRowTable.r25.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 642235425 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(2,473440),(4,19200),(5,48),(6,-19200),(7,25918),(8,995),(9,199),(11,9552),(12,2388),(13,-796),(14,3980),(15,995),(16,796),(17,1990),(21,796),(23,3980),(25,3980),(26,48),(31,199)]
private def b20wq : List (ℤ × Form) := [(473440,AlphaNonzeroCrossRowTable.r2.form),(19200,AlphaNonzeroCrossRowTable.r4.form),(48,AlphaNonzeroCrossRowTable.r5.form),(-19200,AlphaNonzeroCrossRowTable.r6.form),(25918,AlphaNonzeroCrossRowTable.r7.form),(995,AlphaNonzeroCrossRowTable.r8.form),(199,AlphaNonzeroCrossRowTable.r9.form),(9552,AlphaNonzeroCrossRowTable.r11.form),(2388,AlphaNonzeroCrossRowTable.r12.form),(-796,AlphaNonzeroCrossRowTable.r13.form),(3980,AlphaNonzeroCrossRowTable.r14.form),(995,AlphaNonzeroCrossRowTable.r15.form),(796,AlphaNonzeroCrossRowTable.r16.form),(1990,AlphaNonzeroCrossRowTable.r17.form),(796,AlphaNonzeroCrossRowTable.r21.form),(3980,AlphaNonzeroCrossRowTable.r23.form),(3980,AlphaNonzeroCrossRowTable.r25.form),(48,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 3608591407 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(2,473440),(4,19200),(5,48),(6,-19200),(7,25918),(8,995),(9,995),(11,9552),(12,1990),(13,-796),(14,3980),(15,995),(16,796),(17,1990),(22,398),(23,3980),(25,3980),(26,48),(31,199)]
private def b21wq : List (ℤ × Form) := [(473440,AlphaNonzeroCrossRowTable.r2.form),(19200,AlphaNonzeroCrossRowTable.r4.form),(48,AlphaNonzeroCrossRowTable.r5.form),(-19200,AlphaNonzeroCrossRowTable.r6.form),(25918,AlphaNonzeroCrossRowTable.r7.form),(995,AlphaNonzeroCrossRowTable.r8.form),(995,AlphaNonzeroCrossRowTable.r9.form),(9552,AlphaNonzeroCrossRowTable.r11.form),(1990,AlphaNonzeroCrossRowTable.r12.form),(-796,AlphaNonzeroCrossRowTable.r13.form),(3980,AlphaNonzeroCrossRowTable.r14.form),(995,AlphaNonzeroCrossRowTable.r15.form),(796,AlphaNonzeroCrossRowTable.r16.form),(1990,AlphaNonzeroCrossRowTable.r17.form),(398,AlphaNonzeroCrossRowTable.r22.form),(3980,AlphaNonzeroCrossRowTable.r23.form),(3980,AlphaNonzeroCrossRowTable.r25.form),(48,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 3608591407 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,398),(11,1592),(12,398),(14,796),(15,199),(17,398),(24,199),(25,796),(26,8),(31,199)]
private def b22wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(398,AlphaNonzeroCrossRowTable.r9.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(398,AlphaNonzeroCrossRowTable.r12.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(199,AlphaNonzeroCrossRowTable.r24.form),(796,AlphaNonzeroCrossRowTable.r25.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 642235425 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(2,79968),(4,3200),(5,8),(6,-3200),(7,4386),(9,398),(11,1592),(12,398),(14,796),(15,199),(17,398),(24,199),(25,796),(26,8),(31,199)]
private def b23wq : List (ℤ × Form) := [(79968,AlphaNonzeroCrossRowTable.r2.form),(3200,AlphaNonzeroCrossRowTable.r4.form),(8,AlphaNonzeroCrossRowTable.r5.form),(-3200,AlphaNonzeroCrossRowTable.r6.form),(4386,AlphaNonzeroCrossRowTable.r7.form),(398,AlphaNonzeroCrossRowTable.r9.form),(1592,AlphaNonzeroCrossRowTable.r11.form),(398,AlphaNonzeroCrossRowTable.r12.form),(796,AlphaNonzeroCrossRowTable.r14.form),(199,AlphaNonzeroCrossRowTable.r15.form),(398,AlphaNonzeroCrossRowTable.r17.form),(199,AlphaNonzeroCrossRowTable.r24.form),(796,AlphaNonzeroCrossRowTable.r25.form),(8,AlphaNonzeroCrossRowTable.r26.form),(199,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 642235425 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b24w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,60010930354037574),(10,480087442832300592),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(20,60010930354037574),(27,11),(31,60010930354037574)]
private def b24wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(480087442832300592,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(60010930354037574,AlphaNonzeroCrossRowTable.r20.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b24w_scan : scanOk active24 rows.toList 0 b24w b24wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b24w b24wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).1
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b25w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,60010930354037574),(10,480087442832300592),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(20,60010930354037574),(27,11),(31,60010930354037574)]
private def b25wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(480087442832300592,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(60010930354037574,AlphaNonzeroCrossRowTable.r20.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b25w_scan : scanOk active25 rows.toList 0 b25w b25wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b25w b25wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).1
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b26w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(8,60010930354037574),(9,60010930354037574),(10,240043721416150296),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(23,240043721416150296),(27,11),(31,60010930354037574)]
private def b26wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r8.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(240043721416150296,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(240043721416150296,AlphaNonzeroCrossRowTable.r23.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b26w_scan : scanOk active26 rows.toList 0 b26w b26wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b26w b26wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).1
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b27w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(8,60010930354037574),(9,60010930354037574),(10,240043721416150296),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(23,240043721416150296),(27,11),(31,60010930354037574)]
private def b27wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r8.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(240043721416150296,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(240043721416150296,AlphaNonzeroCrossRowTable.r23.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b27w_scan : scanOk active27 rows.toList 0 b27w b27wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b27w b27wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).1
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b28w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,120021860708075148),(10,360065582124225444),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(24,60010930354037574),(27,11),(31,60010930354037574)]
private def b28wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(120021860708075148,AlphaNonzeroCrossRowTable.r9.form),(360065582124225444,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(60010930354037574,AlphaNonzeroCrossRowTable.r24.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b28w_scan : scanOk active28 rows.toList 0 b28w b28wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b28w b28wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).1
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b29w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,120021860708075148),(10,360065582124225444),(11,480087442832300592),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(19,240043721416150296),(24,60010930354037574),(27,11),(31,60010930354037574)]
private def b29wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(120021860708075148,AlphaNonzeroCrossRowTable.r9.form),(360065582124225444,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r19.form),(60010930354037574,AlphaNonzeroCrossRowTable.r24.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b29w_scan : scanOk active29 rows.toList 0 b29w b29wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b29w b29wq 16872264697049237260166 x hx h (by decide)
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).1
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b30w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,60010930354037574),(10,120021860708075148),(11,480087442832300592),(12,120021860708075148),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(20,60010930354037574),(25,240043721416150296),(27,11),(31,60010930354037574)]
private def b30wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(120021860708075148,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(120021860708075148,AlphaNonzeroCrossRowTable.r12.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(60010930354037574,AlphaNonzeroCrossRowTable.r20.form),(240043721416150296,AlphaNonzeroCrossRowTable.r25.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b30w_scan : scanOk active30 rows.toList 0 b30w b30wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b30w b30wq 16872144675188529185018 x hx h (by decide)
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).1
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b31w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,60010930354037574),(10,120021860708075148),(11,480087442832300592),(12,120021860708075148),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(20,60010930354037574),(25,240043721416150296),(27,11),(31,60010930354037574)]
private def b31wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(120021860708075148,AlphaNonzeroCrossRowTable.r10.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(120021860708075148,AlphaNonzeroCrossRowTable.r12.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(60010930354037574,AlphaNonzeroCrossRowTable.r20.form),(240043721416150296,AlphaNonzeroCrossRowTable.r25.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b31w_scan : scanOk active31 rows.toList 0 b31w b31wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b31w b31wq 16872144675188529185018 x hx h (by decide)
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).1
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b32w : Weights := [(0,11493693232683710604),(1,825489091300298604),(2,2171229948429218100),(3,13318004921000),(5,-7801420946024884620),(6,9841792578062162136),(8,300054651770187870),(9,60010930354037574),(11,2880524656993803552),(12,720131164248450888),(13,-240043721416150296),(14,1200218607080751480),(15,300054651770187870),(16,240043721416150296),(17,600109303540375740),(21,240043721416150296),(23,1200218607080751480),(25,1200218607080751480),(27,65),(31,60010930354037574)]
private def b32wq : List (ℤ × Form) := [(11493693232683710604,AlphaNonzeroCrossRowTable.r0.form),(825489091300298604,AlphaNonzeroCrossRowTable.r1.form),(2171229948429218100,AlphaNonzeroCrossRowTable.r2.form),(13318004921000,AlphaNonzeroCrossRowTable.r3.form),(-7801420946024884620,AlphaNonzeroCrossRowTable.r5.form),(9841792578062162136,AlphaNonzeroCrossRowTable.r6.form),(300054651770187870,AlphaNonzeroCrossRowTable.r8.form),(60010930354037574,AlphaNonzeroCrossRowTable.r9.form),(2880524656993803552,AlphaNonzeroCrossRowTable.r11.form),(720131164248450888,AlphaNonzeroCrossRowTable.r12.form),(-240043721416150296,AlphaNonzeroCrossRowTable.r13.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r14.form),(300054651770187870,AlphaNonzeroCrossRowTable.r15.form),(240043721416150296,AlphaNonzeroCrossRowTable.r16.form),(600109303540375740,AlphaNonzeroCrossRowTable.r17.form),(240043721416150296,AlphaNonzeroCrossRowTable.r21.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r23.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r25.form),(65,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b32w_scan : scanOk active32 rows.toList 0 b32w b32wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b32w b32wq 8169951120071663968886 x hx h (by decide)
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).1
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b33w : Weights := [(0,11493693232683710604),(1,825489091300298604),(2,2171229948429218100),(3,13318004921000),(5,-7801420946024884620),(6,9841792578062162136),(8,300054651770187870),(9,300054651770187870),(11,2880524656993803552),(12,600109303540375740),(13,-240043721416150296),(14,1200218607080751480),(15,300054651770187870),(16,240043721416150296),(17,600109303540375740),(22,120021860708075148),(23,1200218607080751480),(25,1200218607080751480),(27,65),(31,60010930354037574)]
private def b33wq : List (ℤ × Form) := [(11493693232683710604,AlphaNonzeroCrossRowTable.r0.form),(825489091300298604,AlphaNonzeroCrossRowTable.r1.form),(2171229948429218100,AlphaNonzeroCrossRowTable.r2.form),(13318004921000,AlphaNonzeroCrossRowTable.r3.form),(-7801420946024884620,AlphaNonzeroCrossRowTable.r5.form),(9841792578062162136,AlphaNonzeroCrossRowTable.r6.form),(300054651770187870,AlphaNonzeroCrossRowTable.r8.form),(300054651770187870,AlphaNonzeroCrossRowTable.r9.form),(2880524656993803552,AlphaNonzeroCrossRowTable.r11.form),(600109303540375740,AlphaNonzeroCrossRowTable.r12.form),(-240043721416150296,AlphaNonzeroCrossRowTable.r13.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r14.form),(300054651770187870,AlphaNonzeroCrossRowTable.r15.form),(240043721416150296,AlphaNonzeroCrossRowTable.r16.form),(600109303540375740,AlphaNonzeroCrossRowTable.r17.form),(120021860708075148,AlphaNonzeroCrossRowTable.r22.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r23.form),(1200218607080751480,AlphaNonzeroCrossRowTable.r25.form),(65,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b33w_scan : scanOk active33 rows.toList 0 b33w b33wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b33w b33wq 8169951120071663968886 x hx h (by decide)
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).1
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b34w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,120021860708075148),(11,480087442832300592),(12,120021860708075148),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(24,60010930354037574),(25,240043721416150296),(27,11),(31,60010930354037574)]
private def b34wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(120021860708075148,AlphaNonzeroCrossRowTable.r9.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(120021860708075148,AlphaNonzeroCrossRowTable.r12.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(60010930354037574,AlphaNonzeroCrossRowTable.r24.form),(240043721416150296,AlphaNonzeroCrossRowTable.r25.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b34w_scan : scanOk active34 rows.toList 0 b34w b34wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b34w b34wq 16872144675188529185018 x hx h (by decide)
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).1
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b35w : Weights := [(0,1930314625751634084),(1,124926232594441284),(2,662877340707898812),(3,2253816217400),(5,-1320240467788826628),(6,1680306049913052072),(9,120021860708075148),(11,480087442832300592),(12,120021860708075148),(14,240043721416150296),(15,60010930354037574),(17,120021860708075148),(24,60010930354037574),(25,240043721416150296),(27,11),(31,60010930354037574)]
private def b35wq : List (ℤ × Form) := [(1930314625751634084,AlphaNonzeroCrossRowTable.r0.form),(124926232594441284,AlphaNonzeroCrossRowTable.r1.form),(662877340707898812,AlphaNonzeroCrossRowTable.r2.form),(2253816217400,AlphaNonzeroCrossRowTable.r3.form),(-1320240467788826628,AlphaNonzeroCrossRowTable.r5.form),(1680306049913052072,AlphaNonzeroCrossRowTable.r6.form),(120021860708075148,AlphaNonzeroCrossRowTable.r9.form),(480087442832300592,AlphaNonzeroCrossRowTable.r11.form),(120021860708075148,AlphaNonzeroCrossRowTable.r12.form),(240043721416150296,AlphaNonzeroCrossRowTable.r14.form),(60010930354037574,AlphaNonzeroCrossRowTable.r15.form),(120021860708075148,AlphaNonzeroCrossRowTable.r17.form),(60010930354037574,AlphaNonzeroCrossRowTable.r24.form),(240043721416150296,AlphaNonzeroCrossRowTable.r25.form),(11,AlphaNonzeroCrossRowTable.r27.form),(60010930354037574,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b35w_scan : scanOk active35 rows.toList 0 b35w b35wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b35w b35wq 16872144675188529185018 x hx h (by decide)
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).1
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b36w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,120021852466475867),(10,960174819731806936),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(20,120021852466475867),(28,22),(31,120021852466475867)]
private def b36wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(960174819731806936,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(120021852466475867,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b36w_scan : scanOk active36 rows.toList 0 b36w b36wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b36w b36wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).1
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b37w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,120021852466475867),(10,960174819731806936),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(20,120021852466475867),(28,22),(31,120021852466475867)]
private def b37wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(960174819731806936,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(120021852466475867,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b37w_scan : scanOk active37 rows.toList 0 b37w b37wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b37w b37wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).1
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b38w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(8,120021852466475867),(9,120021852466475867),(10,480087409865903468),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(23,480087409865903468),(28,22),(31,120021852466475867)]
private def b38wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r8.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(480087409865903468,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(480087409865903468,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b38w_scan : scanOk active38 rows.toList 0 b38w b38wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b38w b38wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).1
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b39w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(8,120021852466475867),(9,120021852466475867),(10,480087409865903468),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(23,480087409865903468),(28,22),(31,120021852466475867)]
private def b39wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r8.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(480087409865903468,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(480087409865903468,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b39w_scan : scanOk active39 rows.toList 0 b39w b39wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b39w b39wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).1
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b40w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,240043704932951734),(10,720131114798855202),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(24,120021852466475867),(28,22),(31,120021852466475867)]
private def b40wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(240043704932951734,AlphaNonzeroCrossRowTable.r9.form),(720131114798855202,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(120021852466475867,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b40w_scan : scanOk active40 rows.toList 0 b40w b40wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b40w b40wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).1
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b41w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,240043704932951734),(10,720131114798855202),(11,960174819731806936),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(19,480087409865903468),(24,120021852466475867),(28,22),(31,120021852466475867)]
private def b41wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(240043704932951734,AlphaNonzeroCrossRowTable.r9.form),(720131114798855202,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r19.form),(120021852466475867,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b41w_scan : scanOk active41 rows.toList 0 b41w b41wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b41w b41wq 33808407730898501835889 x hx h (by decide)
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).1
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b42w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,120021852466475867),(10,240043704932951734),(11,960174819731806936),(12,240043704932951734),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(20,120021852466475867),(25,480087409865903468),(28,22),(31,120021852466475867)]
private def b42wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(240043704932951734,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(240043704932951734,AlphaNonzeroCrossRowTable.r12.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(120021852466475867,AlphaNonzeroCrossRowTable.r20.form),(480087409865903468,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b42w_scan : scanOk active42 rows.toList 0 b42w b42wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b42w b42wq 33808167687193568884155 x hx h (by decide)
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).1
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b43w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,120021852466475867),(10,240043704932951734),(11,960174819731806936),(12,240043704932951734),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(20,120021852466475867),(25,480087409865903468),(28,22),(31,120021852466475867)]
private def b43wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(240043704932951734,AlphaNonzeroCrossRowTable.r10.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(240043704932951734,AlphaNonzeroCrossRowTable.r12.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(120021852466475867,AlphaNonzeroCrossRowTable.r20.form),(480087409865903468,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b43w_scan : scanOk active43 rows.toList 0 b43w b43wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b43w b43wq 33808167687193568884155 x hx h (by decide)
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).1
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b44w : Weights := [(0,22987415771595290512),(1,1651008953940842512),(2,4344205109745776800),(3,57520711664000),(5,-15602840820641862710),(6,19683583804502042188),(8,600109262332379335),(9,120021852466475867),(11,5761048918390841616),(12,1440262229597710404),(13,-480087409865903468),(14,2400437049329517340),(15,600109262332379335),(16,480087409865903468),(17,1200218524664758670),(21,480087409865903468),(23,2400437049329517340),(25,2400437049329517340),(28,130),(31,120021852466475867)]
private def b44wq : List (ℤ × Form) := [(22987415771595290512,AlphaNonzeroCrossRowTable.r0.form),(1651008953940842512,AlphaNonzeroCrossRowTable.r1.form),(4344205109745776800,AlphaNonzeroCrossRowTable.r2.form),(57520711664000,AlphaNonzeroCrossRowTable.r3.form),(-15602840820641862710,AlphaNonzeroCrossRowTable.r5.form),(19683583804502042188,AlphaNonzeroCrossRowTable.r6.form),(600109262332379335,AlphaNonzeroCrossRowTable.r8.form),(120021852466475867,AlphaNonzeroCrossRowTable.r9.form),(5761048918390841616,AlphaNonzeroCrossRowTable.r11.form),(1440262229597710404,AlphaNonzeroCrossRowTable.r12.form),(-480087409865903468,AlphaNonzeroCrossRowTable.r13.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r14.form),(600109262332379335,AlphaNonzeroCrossRowTable.r15.form),(480087409865903468,AlphaNonzeroCrossRowTable.r16.form),(1200218524664758670,AlphaNonzeroCrossRowTable.r17.form),(480087409865903468,AlphaNonzeroCrossRowTable.r21.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r23.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b44w_scan : scanOk active44 rows.toList 0 b44w b44wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b44w b44wq 16717377709657782679253 x hx h (by decide)
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).1
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b45w : Weights := [(0,22987415771595290512),(1,1651008953940842512),(2,4344205109745776800),(3,57520711664000),(5,-15602840820641862710),(6,19683583804502042188),(8,600109262332379335),(9,600109262332379335),(11,5761048918390841616),(12,1200218524664758670),(13,-480087409865903468),(14,2400437049329517340),(15,600109262332379335),(16,480087409865903468),(17,1200218524664758670),(22,240043704932951734),(23,2400437049329517340),(25,2400437049329517340),(28,130),(31,120021852466475867)]
private def b45wq : List (ℤ × Form) := [(22987415771595290512,AlphaNonzeroCrossRowTable.r0.form),(1651008953940842512,AlphaNonzeroCrossRowTable.r1.form),(4344205109745776800,AlphaNonzeroCrossRowTable.r2.form),(57520711664000,AlphaNonzeroCrossRowTable.r3.form),(-15602840820641862710,AlphaNonzeroCrossRowTable.r5.form),(19683583804502042188,AlphaNonzeroCrossRowTable.r6.form),(600109262332379335,AlphaNonzeroCrossRowTable.r8.form),(600109262332379335,AlphaNonzeroCrossRowTable.r9.form),(5761048918390841616,AlphaNonzeroCrossRowTable.r11.form),(1200218524664758670,AlphaNonzeroCrossRowTable.r12.form),(-480087409865903468,AlphaNonzeroCrossRowTable.r13.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r14.form),(600109262332379335,AlphaNonzeroCrossRowTable.r15.form),(480087409865903468,AlphaNonzeroCrossRowTable.r16.form),(1200218524664758670,AlphaNonzeroCrossRowTable.r17.form),(240043704932951734,AlphaNonzeroCrossRowTable.r22.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r23.form),(2400437049329517340,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b45w_scan : scanOk active45 rows.toList 0 b45w b45wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b45w b45wq 16717377709657782679253 x hx h (by decide)
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).1
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b46w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,240043704932951734),(11,960174819731806936),(12,240043704932951734),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(24,120021852466475867),(25,480087409865903468),(28,22),(31,120021852466475867)]
private def b46wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(240043704932951734,AlphaNonzeroCrossRowTable.r9.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(240043704932951734,AlphaNonzeroCrossRowTable.r12.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(120021852466475867,AlphaNonzeroCrossRowTable.r24.form),(480087409865903468,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b46w_scan : scanOk active46 rows.toList 0 b46w b46wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b46w b46wq 33808167687193568884155 x hx h (by decide)
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).1
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b47w : Weights := [(0,3860634213047455104),(1,249857674675163904),(2,1326049984561166496),(3,9734274281600),(5,-2640480754262469074),(6,3360611869061324276),(9,240043704932951734),(11,960174819731806936),(12,240043704932951734),(14,480087409865903468),(15,120021852466475867),(17,240043704932951734),(24,120021852466475867),(25,480087409865903468),(28,22),(31,120021852466475867)]
private def b47wq : List (ℤ × Form) := [(3860634213047455104,AlphaNonzeroCrossRowTable.r0.form),(249857674675163904,AlphaNonzeroCrossRowTable.r1.form),(1326049984561166496,AlphaNonzeroCrossRowTable.r2.form),(9734274281600,AlphaNonzeroCrossRowTable.r3.form),(-2640480754262469074,AlphaNonzeroCrossRowTable.r5.form),(3360611869061324276,AlphaNonzeroCrossRowTable.r6.form),(240043704932951734,AlphaNonzeroCrossRowTable.r9.form),(960174819731806936,AlphaNonzeroCrossRowTable.r11.form),(240043704932951734,AlphaNonzeroCrossRowTable.r12.form),(480087409865903468,AlphaNonzeroCrossRowTable.r14.form),(120021852466475867,AlphaNonzeroCrossRowTable.r15.form),(240043704932951734,AlphaNonzeroCrossRowTable.r17.form),(120021852466475867,AlphaNonzeroCrossRowTable.r24.form),(480087409865903468,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r28.form),(120021852466475867,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b47w_scan : scanOk active47 rows.toList 0 b47w b47wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b47w b47wq 33808167687193568884155 x hx h (by decide)
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).1
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b48w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,240043721336134769),(10,1920349770689078152),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(20,240043721336134769),(29,22),(31,240043721336134769)]
private def b48wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(240043721336134769,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b48w_scan : scanOk active48 rows.toList 0 b48w b48wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b48w b48wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).1
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b49w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,240043721336134769),(10,1920349770689078152),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(20,240043721336134769),(29,22),(31,240043721336134769)]
private def b49wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(240043721336134769,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b49w_scan : scanOk active49 rows.toList 0 b49w b49wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b49w b49wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).1
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b50w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(8,240043721336134769),(9,240043721336134769),(10,960174885344539076),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(23,960174885344539076),(29,22),(31,240043721336134769)]
private def b50wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r8.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(960174885344539076,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(960174885344539076,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b50w_scan : scanOk active50 rows.toList 0 b50w b50wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b50w b50wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).1
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b51w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(8,240043721336134769),(9,240043721336134769),(10,960174885344539076),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(23,960174885344539076),(29,22),(31,240043721336134769)]
private def b51wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r8.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(960174885344539076,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(960174885344539076,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b51w_scan : scanOk active51 rows.toList 0 b51w b51wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b51w b51wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).1
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b52w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,480087442672269538),(10,1440262328016808614),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(24,240043721336134769),(29,22),(31,240043721336134769)]
private def b52wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(480087442672269538,AlphaNonzeroCrossRowTable.r9.form),(1440262328016808614,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(240043721336134769,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b52w_scan : scanOk active52 rows.toList 0 b52w b52wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b52w b52wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).1
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b53w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,480087442672269538),(10,1440262328016808614),(11,1920349770689078152),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(19,960174885344539076),(24,240043721336134769),(29,22),(31,240043721336134769)]
private def b53wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(480087442672269538,AlphaNonzeroCrossRowTable.r9.form),(1440262328016808614,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r19.form),(240043721336134769,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b53w_scan : scanOk active53 rows.toList 0 b53w b53wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b53w b53wq 67489058765642309139283 x hx h (by decide)
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).1
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b54w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,240043721336134769),(10,480087442672269538),(11,1920349770689078152),(12,480087442672269538),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(20,240043721336134769),(25,960174885344539076),(29,22),(31,240043721336134769)]
private def b54wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(480087442672269538,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(480087442672269538,AlphaNonzeroCrossRowTable.r12.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(240043721336134769,AlphaNonzeroCrossRowTable.r20.form),(960174885344539076,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b54w_scan : scanOk active54 rows.toList 0 b54w b54wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b54w b54wq 67488578678199636869745 x hx h (by decide)
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).1
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b55w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,240043721336134769),(10,480087442672269538),(11,1920349770689078152),(12,480087442672269538),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(20,240043721336134769),(25,960174885344539076),(29,22),(31,240043721336134769)]
private def b55wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(480087442672269538,AlphaNonzeroCrossRowTable.r10.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(480087442672269538,AlphaNonzeroCrossRowTable.r12.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(240043721336134769,AlphaNonzeroCrossRowTable.r20.form),(960174885344539076,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b55w_scan : scanOk active55 rows.toList 0 b55w b55wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b55w b55wq 67488578678199636869745 x hx h (by decide)
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).1
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b56w : Weights := [(0,45974772915409852584),(1,3301956364100596584),(2,8684919790821792600),(3,53272019684000),(5,-31205683773697519970),(6,39367170299126102116),(8,1200218606680673845),(9,240043721336134769),(11,11522098624134468912),(12,2880524656033617228),(13,-960174885344539076),(14,4800874426722695380),(15,1200218606680673845),(16,960174885344539076),(17,2400437213361347690),(21,960174885344539076),(23,4800874426722695380),(25,4800874426722695380),(29,130),(31,240043721336134769)]
private def b56wq : List (ℤ × Form) := [(45974772915409852584,AlphaNonzeroCrossRowTable.r0.form),(3301956364100596584,AlphaNonzeroCrossRowTable.r1.form),(8684919790821792600,AlphaNonzeroCrossRowTable.r2.form),(53272019684000,AlphaNonzeroCrossRowTable.r3.form),(-31205683773697519970,AlphaNonzeroCrossRowTable.r5.form),(39367170299126102116,AlphaNonzeroCrossRowTable.r6.form),(1200218606680673845,AlphaNonzeroCrossRowTable.r8.form),(240043721336134769,AlphaNonzeroCrossRowTable.r9.form),(11522098624134468912,AlphaNonzeroCrossRowTable.r11.form),(2880524656033617228,AlphaNonzeroCrossRowTable.r12.form),(-960174885344539076,AlphaNonzeroCrossRowTable.r13.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r14.form),(1200218606680673845,AlphaNonzeroCrossRowTable.r15.form),(960174885344539076,AlphaNonzeroCrossRowTable.r16.form),(2400437213361347690,AlphaNonzeroCrossRowTable.r17.form),(960174885344539076,AlphaNonzeroCrossRowTable.r21.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r23.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b56w_scan : scanOk active56 rows.toList 0 b56w b56wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b56w b56wq 32679804469050418529471 x hx h (by decide)
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).1
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b57w : Weights := [(0,45974772915409852584),(1,3301956364100596584),(2,8684919790821792600),(3,53272019684000),(5,-31205683773697519970),(6,39367170299126102116),(8,1200218606680673845),(9,1200218606680673845),(11,11522098624134468912),(12,2400437213361347690),(13,-960174885344539076),(14,4800874426722695380),(15,1200218606680673845),(16,960174885344539076),(17,2400437213361347690),(22,480087442672269538),(23,4800874426722695380),(25,4800874426722695380),(29,130),(31,240043721336134769)]
private def b57wq : List (ℤ × Form) := [(45974772915409852584,AlphaNonzeroCrossRowTable.r0.form),(3301956364100596584,AlphaNonzeroCrossRowTable.r1.form),(8684919790821792600,AlphaNonzeroCrossRowTable.r2.form),(53272019684000,AlphaNonzeroCrossRowTable.r3.form),(-31205683773697519970,AlphaNonzeroCrossRowTable.r5.form),(39367170299126102116,AlphaNonzeroCrossRowTable.r6.form),(1200218606680673845,AlphaNonzeroCrossRowTable.r8.form),(1200218606680673845,AlphaNonzeroCrossRowTable.r9.form),(11522098624134468912,AlphaNonzeroCrossRowTable.r11.form),(2400437213361347690,AlphaNonzeroCrossRowTable.r12.form),(-960174885344539076,AlphaNonzeroCrossRowTable.r13.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r14.form),(1200218606680673845,AlphaNonzeroCrossRowTable.r15.form),(960174885344539076,AlphaNonzeroCrossRowTable.r16.form),(2400437213361347690,AlphaNonzeroCrossRowTable.r17.form),(480087442672269538,AlphaNonzeroCrossRowTable.r22.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r23.form),(4800874426722695380,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b57w_scan : scanOk active57 rows.toList 0 b57w b57wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b57w b57wq 32679804469050418529471 x hx h (by decide)
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).1
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b58w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,480087442672269538),(11,1920349770689078152),(12,480087442672269538),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(24,240043721336134769),(25,960174885344539076),(29,22),(31,240043721336134769)]
private def b58wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(480087442672269538,AlphaNonzeroCrossRowTable.r9.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(480087442672269538,AlphaNonzeroCrossRowTable.r12.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(240043721336134769,AlphaNonzeroCrossRowTable.r24.form),(960174885344539076,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b58w_scan : scanOk active58 rows.toList 0 b58w b58wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b58w b58wq 67488578678199636869745 x hx h (by decide)
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).1
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b59w : Weights := [(0,7721258500432772648),(1,499704930211206248),(2,2651509361947736072),(3,9015264869600),(5,-5280961869394964918),(6,6721224197411773532),(9,480087442672269538),(11,1920349770689078152),(12,480087442672269538),(14,960174885344539076),(15,240043721336134769),(17,480087442672269538),(24,240043721336134769),(25,960174885344539076),(29,22),(31,240043721336134769)]
private def b59wq : List (ℤ × Form) := [(7721258500432772648,AlphaNonzeroCrossRowTable.r0.form),(499704930211206248,AlphaNonzeroCrossRowTable.r1.form),(2651509361947736072,AlphaNonzeroCrossRowTable.r2.form),(9015264869600,AlphaNonzeroCrossRowTable.r3.form),(-5280961869394964918,AlphaNonzeroCrossRowTable.r5.form),(6721224197411773532,AlphaNonzeroCrossRowTable.r6.form),(480087442672269538,AlphaNonzeroCrossRowTable.r9.form),(1920349770689078152,AlphaNonzeroCrossRowTable.r11.form),(480087442672269538,AlphaNonzeroCrossRowTable.r12.form),(960174885344539076,AlphaNonzeroCrossRowTable.r14.form),(240043721336134769,AlphaNonzeroCrossRowTable.r15.form),(480087442672269538,AlphaNonzeroCrossRowTable.r17.form),(240043721336134769,AlphaNonzeroCrossRowTable.r24.form),(960174885344539076,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r29.form),(240043721336134769,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b59w_scan : scanOk active59 rows.toList 0 b59w b59wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b59w b59wq 67488578678199636869745 x hx h (by decide)
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).1
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b60w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,240043704852936207),(10,1920349638823489656),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(20,240043704852936207),(30,22),(31,240043704852936207)]
private def b60wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(240043704852936207,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b60w_scan : scanOk active60 rows.toList 0 b60w b60wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b60w b60wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).1
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b61w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,240043704852936207),(10,1920349638823489656),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(20,240043704852936207),(30,22),(31,240043704852936207)]
private def b61wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(240043704852936207,AlphaNonzeroCrossRowTable.r20.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b61w_scan : scanOk active61 rows.toList 0 b61w b61wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b61w b61wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).1
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b62w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(8,240043704852936207),(9,240043704852936207),(10,960174819411744828),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(23,960174819411744828),(30,22),(31,240043704852936207)]
private def b62wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r8.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(960174819411744828,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(960174819411744828,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b62w_scan : scanOk active62 rows.toList 0 b62w b62wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b62w b62wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).1
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b63w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(8,240043704852936207),(9,240043704852936207),(10,960174819411744828),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(23,960174819411744828),(30,22),(31,240043704852936207)]
private def b63wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r8.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(960174819411744828,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(960174819411744828,AlphaNonzeroCrossRowTable.r23.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b63w_scan : scanOk active63 rows.toList 0 b63w b63wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b63w b63wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).1
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b64w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,480087409705872414),(10,1440262229117617242),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(24,240043704852936207),(30,22),(31,240043704852936207)]
private def b64wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(480087409705872414,AlphaNonzeroCrossRowTable.r9.form),(1440262229117617242,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(240043704852936207,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b64w_scan : scanOk active64 rows.toList 0 b64w b64wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b64w b64wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).1
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b65w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,480087409705872414),(10,1440262229117617242),(11,1920349638823489656),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(19,960174819411744828),(24,240043704852936207),(30,22),(31,240043704852936207)]
private def b65wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(480087409705872414,AlphaNonzeroCrossRowTable.r9.form),(1440262229117617242,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r19.form),(240043704852936207,AlphaNonzeroCrossRowTable.r24.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b65w_scan : scanOk active65 rows.toList 0 b65w b65wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b65w b65wq 67616815439242363770397 x hx h (by decide)
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).1
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b66w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,240043704852936207),(10,480087409705872414),(11,1920349638823489656),(12,480087409705872414),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(20,240043704852936207),(25,960174819411744828),(30,22),(31,240043704852936207)]
private def b66wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(480087409705872414,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(480087409705872414,AlphaNonzeroCrossRowTable.r12.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(240043704852936207,AlphaNonzeroCrossRowTable.r20.form),(960174819411744828,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b66w_scan : scanOk active66 rows.toList 0 b66w b66wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b66w b66wq 67616335351832657897983 x hx h (by decide)
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).1
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b67w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,240043704852936207),(10,480087409705872414),(11,1920349638823489656),(12,480087409705872414),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(20,240043704852936207),(25,960174819411744828),(30,22),(31,240043704852936207)]
private def b67wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(480087409705872414,AlphaNonzeroCrossRowTable.r10.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(480087409705872414,AlphaNonzeroCrossRowTable.r12.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(240043704852936207,AlphaNonzeroCrossRowTable.r20.form),(960174819411744828,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b67w_scan : scanOk active67 rows.toList 0 b67w b67wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b67w b67wq 67616335351832657897983 x hx h (by decide)
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).1
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b68w : Weights := [(0,45974831527865591192),(1,3302017906781087192),(2,8688410216596473800),(3,115041423328000),(5,-31205681630881706910),(6,39367167595881537948),(8,1200218524264681035),(9,240043704852936207),(11,11522097832940937936),(12,2880524458235234484),(13,-960174819411744828),(14,4800874097058724140),(15,1200218524264681035),(16,960174819411744828),(17,2400437048529362070),(21,960174819411744828),(23,4800874097058724140),(25,4800874097058724140),(30,130),(31,240043704852936207)]
private def b68wq : List (ℤ × Form) := [(45974831527865591192,AlphaNonzeroCrossRowTable.r0.form),(3302017906781087192,AlphaNonzeroCrossRowTable.r1.form),(8688410216596473800,AlphaNonzeroCrossRowTable.r2.form),(115041423328000,AlphaNonzeroCrossRowTable.r3.form),(-31205681630881706910,AlphaNonzeroCrossRowTable.r5.form),(39367167595881537948,AlphaNonzeroCrossRowTable.r6.form),(1200218524264681035,AlphaNonzeroCrossRowTable.r8.form),(240043704852936207,AlphaNonzeroCrossRowTable.r9.form),(11522097832940937936,AlphaNonzeroCrossRowTable.r11.form),(2880524458235234484,AlphaNonzeroCrossRowTable.r12.form),(-960174819411744828,AlphaNonzeroCrossRowTable.r13.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r14.form),(1200218524264681035,AlphaNonzeroCrossRowTable.r15.form),(960174819411744828,AlphaNonzeroCrossRowTable.r16.form),(2400437048529362070,AlphaNonzeroCrossRowTable.r17.form),(960174819411744828,AlphaNonzeroCrossRowTable.r21.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r23.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b68w_scan : scanOk active68 rows.toList 0 b68w b68wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b68w b68wq 33434755408079328012433 x hx h (by decide)
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).1
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b69w : Weights := [(0,45974831527865591192),(1,3302017906781087192),(2,8688410216596473800),(3,115041423328000),(5,-31205681630881706910),(6,39367167595881537948),(8,1200218524264681035),(9,1200218524264681035),(11,11522097832940937936),(12,2400437048529362070),(13,-960174819411744828),(14,4800874097058724140),(15,1200218524264681035),(16,960174819411744828),(17,2400437048529362070),(22,480087409705872414),(23,4800874097058724140),(25,4800874097058724140),(30,130),(31,240043704852936207)]
private def b69wq : List (ℤ × Form) := [(45974831527865591192,AlphaNonzeroCrossRowTable.r0.form),(3302017906781087192,AlphaNonzeroCrossRowTable.r1.form),(8688410216596473800,AlphaNonzeroCrossRowTable.r2.form),(115041423328000,AlphaNonzeroCrossRowTable.r3.form),(-31205681630881706910,AlphaNonzeroCrossRowTable.r5.form),(39367167595881537948,AlphaNonzeroCrossRowTable.r6.form),(1200218524264681035,AlphaNonzeroCrossRowTable.r8.form),(1200218524264681035,AlphaNonzeroCrossRowTable.r9.form),(11522097832940937936,AlphaNonzeroCrossRowTable.r11.form),(2400437048529362070,AlphaNonzeroCrossRowTable.r12.form),(-960174819411744828,AlphaNonzeroCrossRowTable.r13.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r14.form),(1200218524264681035,AlphaNonzeroCrossRowTable.r15.form),(960174819411744828,AlphaNonzeroCrossRowTable.r16.form),(2400437048529362070,AlphaNonzeroCrossRowTable.r17.form),(480087409705872414,AlphaNonzeroCrossRowTable.r22.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r23.form),(4800874097058724140,AlphaNonzeroCrossRowTable.r25.form),(130,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b69w_scan : scanOk active69 rows.toList 0 b69w b69wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b69w b69wq 33434755408079328012433 x hx h (by decide)
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).1
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b70w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,480087409705872414),(11,1920349638823489656),(12,480087409705872414),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(24,240043704852936207),(25,960174819411744828),(30,22),(31,240043704852936207)]
private def b70wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(480087409705872414,AlphaNonzeroCrossRowTable.r9.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(480087409705872414,AlphaNonzeroCrossRowTable.r12.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(240043704852936207,AlphaNonzeroCrossRowTable.r24.form),(960174819411744828,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b70w_scan : scanOk active70 rows.toList 0 b70w b70wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b70w b70wq 67616335351832657897983 x hx h (by decide)
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).1
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b71w : Weights := [(0,7721268423521146520),(1,499715349183768920),(2,2652099968238473816),(3,19468548563200),(5,-5280961506764596554),(6,6721223735882213796),(9,480087409705872414),(11,1920349638823489656),(12,480087409705872414),(14,960174819411744828),(15,240043704852936207),(17,480087409705872414),(24,240043704852936207),(25,960174819411744828),(30,22),(31,240043704852936207)]
private def b71wq : List (ℤ × Form) := [(7721268423521146520,AlphaNonzeroCrossRowTable.r0.form),(499715349183768920,AlphaNonzeroCrossRowTable.r1.form),(2652099968238473816,AlphaNonzeroCrossRowTable.r2.form),(19468548563200,AlphaNonzeroCrossRowTable.r3.form),(-5280961506764596554,AlphaNonzeroCrossRowTable.r5.form),(6721223735882213796,AlphaNonzeroCrossRowTable.r6.form),(480087409705872414,AlphaNonzeroCrossRowTable.r9.form),(1920349638823489656,AlphaNonzeroCrossRowTable.r11.form),(480087409705872414,AlphaNonzeroCrossRowTable.r12.form),(960174819411744828,AlphaNonzeroCrossRowTable.r14.form),(240043704852936207,AlphaNonzeroCrossRowTable.r15.form),(480087409705872414,AlphaNonzeroCrossRowTable.r17.form),(240043704852936207,AlphaNonzeroCrossRowTable.r24.form),(960174819411744828,AlphaNonzeroCrossRowTable.r25.form),(22,AlphaNonzeroCrossRowTable.r30.form),(240043704852936207,AlphaNonzeroCrossRowTable.r31.form)]
private theorem b71w_scan : scanOk active71 rows.toList 0 b71w b71wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b71w b71wq 67616335351832657897983 x hx h (by decide)
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).1
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).2
    (by decide +kernel)
end case71
end alphaNonzeroCross
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaNonzeroCross

-- merged module BetaKernelAlphaNonzeroCrossRows
section Merged_BetaKernelAlphaNonzeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross
open AlphaNonzeroCrossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaNonzeroCross.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaNonzeroCross.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaNonzeroCross.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaNonzeroCross.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaNonzeroCross.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaNonzeroCross.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaNonzeroCross.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaNonzeroCross.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaNonzeroCross.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaNonzeroCross.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaNonzeroCross.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaNonzeroCross.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaNonzeroCross.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaNonzeroCross.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaNonzeroCross.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaNonzeroCross.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaNonzeroCross.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaNonzeroCross.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaNonzeroCross.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaNonzeroCross.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaNonzeroCross.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaNonzeroCross.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaNonzeroCross.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaNonzeroCross.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaNonzeroCross.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaNonzeroCross.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaNonzeroCross.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaNonzeroCross.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaNonzeroCross.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaNonzeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaNonzeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 19)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaNonzeroCross.Holds x 31 := by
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
  row31 : Predicate31 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate23 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact e31
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact e31
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case48.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active48,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case49.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active49,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case50.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active50,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case51.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active51,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case52.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active52,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case53.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active53,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case54.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active54,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case55.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active55,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case56.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active56,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case57.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active57,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case58.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active58,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case59.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active59,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case60.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active60,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case61.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active61,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case62.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active62,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case63.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active63,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case64.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active64,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case65.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active65,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case66.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active66,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case67.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active67,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case68.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active68,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case69.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active69,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case70.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active70,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i) (e31 : BetaKernel.alphaNonzeroCross.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross.case71.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross.active71,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.alphaNonzeroCross.Holds x i.val by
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
  have e31 : BetaKernel.alphaNonzeroCross.Holds x 31 := predicate31 x hx source.row31
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v
  · exact exclude_case0 x hx rows e31 p h u v
  · exact exclude_case1 x hx rows e31 p h u v
  · exact exclude_case2 x hx rows e31 p h u v
  · exact exclude_case3 x hx rows e31 p h u v
  · exact exclude_case4 x hx rows e31 p h u v
  · exact exclude_case5 x hx rows e31 p h u v
  · exact exclude_case6 x hx rows e31 p h u v
  · exact exclude_case7 x hx rows e31 p h u v
  · exact exclude_case8 x hx rows e31 p h u v
  · exact exclude_case9 x hx rows e31 p h u v
  · exact exclude_case10 x hx rows e31 p h u v
  · exact exclude_case11 x hx rows e31 p h u v
  · exact exclude_case12 x hx rows e31 p h u v
  · exact exclude_case13 x hx rows e31 p h u v
  · exact exclude_case14 x hx rows e31 p h u v
  · exact exclude_case15 x hx rows e31 p h u v
  · exact exclude_case16 x hx rows e31 p h u v
  · exact exclude_case17 x hx rows e31 p h u v
  · exact exclude_case18 x hx rows e31 p h u v
  · exact exclude_case19 x hx rows e31 p h u v
  · exact exclude_case20 x hx rows e31 p h u v
  · exact exclude_case21 x hx rows e31 p h u v
  · exact exclude_case22 x hx rows e31 p h u v
  · exact exclude_case23 x hx rows e31 p h u v
  · exact exclude_case24 x hx rows e31 p h u v
  · exact exclude_case25 x hx rows e31 p h u v
  · exact exclude_case26 x hx rows e31 p h u v
  · exact exclude_case27 x hx rows e31 p h u v
  · exact exclude_case28 x hx rows e31 p h u v
  · exact exclude_case29 x hx rows e31 p h u v
  · exact exclude_case30 x hx rows e31 p h u v
  · exact exclude_case31 x hx rows e31 p h u v
  · exact exclude_case32 x hx rows e31 p h u v
  · exact exclude_case33 x hx rows e31 p h u v
  · exact exclude_case34 x hx rows e31 p h u v
  · exact exclude_case35 x hx rows e31 p h u v
  · exact exclude_case36 x hx rows e31 p h u v
  · exact exclude_case37 x hx rows e31 p h u v
  · exact exclude_case38 x hx rows e31 p h u v
  · exact exclude_case39 x hx rows e31 p h u v
  · exact exclude_case40 x hx rows e31 p h u v
  · exact exclude_case41 x hx rows e31 p h u v
  · exact exclude_case42 x hx rows e31 p h u v
  · exact exclude_case43 x hx rows e31 p h u v
  · exact exclude_case44 x hx rows e31 p h u v
  · exact exclude_case45 x hx rows e31 p h u v
  · exact exclude_case46 x hx rows e31 p h u v
  · exact exclude_case47 x hx rows e31 p h u v
  · exact exclude_case48 x hx rows e31 p h u v
  · exact exclude_case49 x hx rows e31 p h u v
  · exact exclude_case50 x hx rows e31 p h u v
  · exact exclude_case51 x hx rows e31 p h u v
  · exact exclude_case52 x hx rows e31 p h u v
  · exact exclude_case53 x hx rows e31 p h u v
  · exact exclude_case54 x hx rows e31 p h u v
  · exact exclude_case55 x hx rows e31 p h u v
  · exact exclude_case56 x hx rows e31 p h u v
  · exact exclude_case57 x hx rows e31 p h u v
  · exact exclude_case58 x hx rows e31 p h u v
  · exact exclude_case59 x hx rows e31 p h u v
  · exact exclude_case60 x hx rows e31 p h u v
  · exact exclude_case61 x hx rows e31 p h u v
  · exact exclude_case62 x hx rows e31 p h u v
  · exact exclude_case63 x hx rows e31 p h u v
  · exact exclude_case64 x hx rows e31 p h u v
  · exact exclude_case65 x hx rows e31 p h u v
  · exact exclude_case66 x hx rows e31 p h u v
  · exact exclude_case67 x hx rows e31 p h u v
  · exact exclude_case68 x hx rows e31 p h u v
  · exact exclude_case69 x hx rows e31 p h u v
  · exact exclude_case70 x hx rows e31 p h u v
  · exact exclude_case71 x hx rows e31 p h u v
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross

end Merged_BetaKernelAlphaNonzeroCrossRows
