import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaNonzeroCross
section Merged_BetaKernelAlphaNonzeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaNonzeroCrossRowTable6412
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-47821) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433373) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 135452963 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n 0 (n (-510) z z) (n 9998 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r22 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r23 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r24 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 140695838 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n (-1) (n (-510) z z) (n 9998 z z))), .lt⟩
def r27 : Row := ⟨(n (-894668905320728047120792) (n 0 (n 0 (n 423029410150 z z) z) (n 220483474221740296 z z)) (n 162167949260908088 (n 440982489967405162 z z) (n (-166971818988835070) z z))), .le⟩
def r28 : Row := ⟨(n (-894662139479549780448992) (n 0 (n 0 (n 1022409196480 z z) z) (n 220484054578246922 z z)) (n 162167935268978936 (n 440983051299254646 z z) (n (-166943122606248200) z z))), .le⟩
def r29 : Row := ⟨(n (-1789337809877180816991458) (n 0 (n 0 (n 846058820300 z z) z) (n 440966948255131288 z z)) (n 324335898383282224 (n 881964979558098078 z z) (n (-333943637835033766) z z))), .le⟩
def r30 : Row := ⟨(n (-1789324278194824283647858) (n 0 (n 0 (n 2044818392960 z z) z) (n 440968108968144540 z z)) (n 324335870399423920 (n 881966102221797046 z z) (n (-333886245069860026) z z))), .le⟩
def r31 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
end AlphaNonzeroCrossRowTable6412
namespace alphaNonzeroCross6412
open AlphaNonzeroCrossRowTable6412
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
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,255),(10,2040),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(20,255),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(2040,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(255,AlphaNonzeroCrossRowTable6412.r20.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,255),(10,2040),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(20,255),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(2040,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(255,AlphaNonzeroCrossRowTable6412.r20.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(8,255),(9,255),(10,1020),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(23,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r8.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(1020,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(1020,AlphaNonzeroCrossRowTable6412.r23.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(8,255),(9,255),(10,1020),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(23,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r8.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(1020,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(1020,AlphaNonzeroCrossRowTable6412.r23.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,510),(10,1530),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(24,255),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(510,AlphaNonzeroCrossRowTable6412.r9.form),(1530,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(255,AlphaNonzeroCrossRowTable6412.r24.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,510),(10,1530),(11,2040),(14,1020),(15,255),(17,510),(18,8),(19,1020),(24,255),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(510,AlphaNonzeroCrossRowTable6412.r9.form),(1530,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(1020,AlphaNonzeroCrossRowTable6412.r19.form),(255,AlphaNonzeroCrossRowTable6412.r24.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 61628839 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,255),(10,510),(11,2040),(12,510),(14,1020),(15,255),(17,510),(18,8),(20,255),(25,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(510,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(510,AlphaNonzeroCrossRowTable6412.r12.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(255,AlphaNonzeroCrossRowTable6412.r20.form),(1020,AlphaNonzeroCrossRowTable6412.r25.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 61628329 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,255),(10,510),(11,2040),(12,510),(14,1020),(15,255),(17,510),(18,8),(20,255),(25,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(255,AlphaNonzeroCrossRowTable6412.r9.form),(510,AlphaNonzeroCrossRowTable6412.r10.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(510,AlphaNonzeroCrossRowTable6412.r12.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(255,AlphaNonzeroCrossRowTable6412.r20.form),(1020,AlphaNonzeroCrossRowTable6412.r25.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 61628329 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,198048),(4,8160),(6,-8160),(7,11050),(8,425),(9,85),(11,4080),(12,1020),(13,-340),(14,1700),(15,425),(16,340),(17,850),(18,16),(21,340),(23,1700),(25,1700),(31,85)]
private def b0wq : List (ℤ × Form) := [(198048,AlphaNonzeroCrossRowTable6412.r2.form),(8160,AlphaNonzeroCrossRowTable6412.r4.form),(-8160,AlphaNonzeroCrossRowTable6412.r6.form),(11050,AlphaNonzeroCrossRowTable6412.r7.form),(425,AlphaNonzeroCrossRowTable6412.r8.form),(85,AlphaNonzeroCrossRowTable6412.r9.form),(4080,AlphaNonzeroCrossRowTable6412.r11.form),(1020,AlphaNonzeroCrossRowTable6412.r12.form),(-340,AlphaNonzeroCrossRowTable6412.r13.form),(1700,AlphaNonzeroCrossRowTable6412.r14.form),(425,AlphaNonzeroCrossRowTable6412.r15.form),(340,AlphaNonzeroCrossRowTable6412.r16.form),(850,AlphaNonzeroCrossRowTable6412.r17.form),(16,AlphaNonzeroCrossRowTable6412.r18.form),(340,AlphaNonzeroCrossRowTable6412.r21.form),(1700,AlphaNonzeroCrossRowTable6412.r23.form),(1700,AlphaNonzeroCrossRowTable6412.r25.form),(85,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 18671213 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,198048),(4,8160),(6,-8160),(7,11050),(8,425),(9,425),(11,4080),(12,850),(13,-340),(14,1700),(15,425),(16,340),(17,850),(18,16),(22,170),(23,1700),(25,1700),(31,85)]
private def b0wq : List (ℤ × Form) := [(198048,AlphaNonzeroCrossRowTable6412.r2.form),(8160,AlphaNonzeroCrossRowTable6412.r4.form),(-8160,AlphaNonzeroCrossRowTable6412.r6.form),(11050,AlphaNonzeroCrossRowTable6412.r7.form),(425,AlphaNonzeroCrossRowTable6412.r8.form),(425,AlphaNonzeroCrossRowTable6412.r9.form),(4080,AlphaNonzeroCrossRowTable6412.r11.form),(850,AlphaNonzeroCrossRowTable6412.r12.form),(-340,AlphaNonzeroCrossRowTable6412.r13.form),(1700,AlphaNonzeroCrossRowTable6412.r14.form),(425,AlphaNonzeroCrossRowTable6412.r15.form),(340,AlphaNonzeroCrossRowTable6412.r16.form),(850,AlphaNonzeroCrossRowTable6412.r17.form),(16,AlphaNonzeroCrossRowTable6412.r18.form),(170,AlphaNonzeroCrossRowTable6412.r22.form),(1700,AlphaNonzeroCrossRowTable6412.r23.form),(1700,AlphaNonzeroCrossRowTable6412.r25.form),(85,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 18671213 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,510),(11,2040),(12,510),(14,1020),(15,255),(17,510),(18,8),(24,255),(25,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(510,AlphaNonzeroCrossRowTable6412.r9.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(510,AlphaNonzeroCrossRowTable6412.r12.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(255,AlphaNonzeroCrossRowTable6412.r24.form),(1020,AlphaNonzeroCrossRowTable6412.r25.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 61628329 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,100384),(4,4080),(6,-4080),(7,5610),(9,510),(11,2040),(12,510),(14,1020),(15,255),(17,510),(18,8),(24,255),(25,1020),(31,255)]
private def b0wq : List (ℤ × Form) := [(100384,AlphaNonzeroCrossRowTable6412.r2.form),(4080,AlphaNonzeroCrossRowTable6412.r4.form),(-4080,AlphaNonzeroCrossRowTable6412.r6.form),(5610,AlphaNonzeroCrossRowTable6412.r7.form),(510,AlphaNonzeroCrossRowTable6412.r9.form),(2040,AlphaNonzeroCrossRowTable6412.r11.form),(510,AlphaNonzeroCrossRowTable6412.r12.form),(1020,AlphaNonzeroCrossRowTable6412.r14.form),(255,AlphaNonzeroCrossRowTable6412.r15.form),(510,AlphaNonzeroCrossRowTable6412.r17.form),(8,AlphaNonzeroCrossRowTable6412.r18.form),(255,AlphaNonzeroCrossRowTable6412.r24.form),(1020,AlphaNonzeroCrossRowTable6412.r25.form),(255,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 61628329 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,127),(10,1016),(11,1016),(14,508),(15,127),(17,254),(19,508),(20,127),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(1016,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(127,AlphaNonzeroCrossRowTable6412.r20.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,127),(10,1016),(11,1016),(14,508),(15,127),(17,254),(19,508),(20,127),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(1016,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(127,AlphaNonzeroCrossRowTable6412.r20.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(8,127),(9,127),(10,508),(11,1016),(14,508),(15,127),(17,254),(19,508),(23,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r8.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(508,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(508,AlphaNonzeroCrossRowTable6412.r23.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(8,127),(9,127),(10,508),(11,1016),(14,508),(15,127),(17,254),(19,508),(23,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r8.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(508,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(508,AlphaNonzeroCrossRowTable6412.r23.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,254),(10,762),(11,1016),(14,508),(15,127),(17,254),(19,508),(24,127),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(254,AlphaNonzeroCrossRowTable6412.r9.form),(762,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(127,AlphaNonzeroCrossRowTable6412.r24.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,254),(10,762),(11,1016),(14,508),(15,127),(17,254),(19,508),(24,127),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(254,AlphaNonzeroCrossRowTable6412.r9.form),(762,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r19.form),(127,AlphaNonzeroCrossRowTable6412.r24.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 30702275 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,127),(10,254),(11,1016),(12,254),(14,508),(15,127),(17,254),(20,127),(25,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(254,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(254,AlphaNonzeroCrossRowTable6412.r12.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(127,AlphaNonzeroCrossRowTable6412.r20.form),(508,AlphaNonzeroCrossRowTable6412.r25.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 30702021 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,127),(10,254),(11,1016),(12,254),(14,508),(15,127),(17,254),(20,127),(25,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(254,AlphaNonzeroCrossRowTable6412.r10.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(254,AlphaNonzeroCrossRowTable6412.r12.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(127,AlphaNonzeroCrossRowTable6412.r20.form),(508,AlphaNonzeroCrossRowTable6412.r25.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 30702021 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(2,296992),(4,12240),(5,24),(6,-12240),(7,16534),(8,635),(9,127),(11,6096),(12,1524),(13,-508),(14,2540),(15,635),(16,508),(17,1270),(21,508),(23,2540),(25,2540),(26,24),(31,127)]
private def b0wq : List (ℤ × Form) := [(296992,AlphaNonzeroCrossRowTable6412.r2.form),(12240,AlphaNonzeroCrossRowTable6412.r4.form),(24,AlphaNonzeroCrossRowTable6412.r5.form),(-12240,AlphaNonzeroCrossRowTable6412.r6.form),(16534,AlphaNonzeroCrossRowTable6412.r7.form),(635,AlphaNonzeroCrossRowTable6412.r8.form),(127,AlphaNonzeroCrossRowTable6412.r9.form),(6096,AlphaNonzeroCrossRowTable6412.r11.form),(1524,AlphaNonzeroCrossRowTable6412.r12.form),(-508,AlphaNonzeroCrossRowTable6412.r13.form),(2540,AlphaNonzeroCrossRowTable6412.r14.form),(635,AlphaNonzeroCrossRowTable6412.r15.form),(508,AlphaNonzeroCrossRowTable6412.r16.form),(1270,AlphaNonzeroCrossRowTable6412.r17.form),(508,AlphaNonzeroCrossRowTable6412.r21.form),(2540,AlphaNonzeroCrossRowTable6412.r23.form),(2540,AlphaNonzeroCrossRowTable6412.r25.form),(24,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 27949167 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(2,296992),(4,12240),(5,24),(6,-12240),(7,16534),(8,635),(9,635),(11,6096),(12,1270),(13,-508),(14,2540),(15,635),(16,508),(17,1270),(22,254),(23,2540),(25,2540),(26,24),(31,127)]
private def b0wq : List (ℤ × Form) := [(296992,AlphaNonzeroCrossRowTable6412.r2.form),(12240,AlphaNonzeroCrossRowTable6412.r4.form),(24,AlphaNonzeroCrossRowTable6412.r5.form),(-12240,AlphaNonzeroCrossRowTable6412.r6.form),(16534,AlphaNonzeroCrossRowTable6412.r7.form),(635,AlphaNonzeroCrossRowTable6412.r8.form),(635,AlphaNonzeroCrossRowTable6412.r9.form),(6096,AlphaNonzeroCrossRowTable6412.r11.form),(1270,AlphaNonzeroCrossRowTable6412.r12.form),(-508,AlphaNonzeroCrossRowTable6412.r13.form),(2540,AlphaNonzeroCrossRowTable6412.r14.form),(635,AlphaNonzeroCrossRowTable6412.r15.form),(508,AlphaNonzeroCrossRowTable6412.r16.form),(1270,AlphaNonzeroCrossRowTable6412.r17.form),(254,AlphaNonzeroCrossRowTable6412.r22.form),(2540,AlphaNonzeroCrossRowTable6412.r23.form),(2540,AlphaNonzeroCrossRowTable6412.r25.form),(24,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 27949167 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,254),(11,1016),(12,254),(14,508),(15,127),(17,254),(24,127),(25,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(254,AlphaNonzeroCrossRowTable6412.r9.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(254,AlphaNonzeroCrossRowTable6412.r12.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(127,AlphaNonzeroCrossRowTable6412.r24.form),(508,AlphaNonzeroCrossRowTable6412.r25.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 30702021 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(2,50176),(4,2040),(5,4),(6,-2040),(7,2798),(9,254),(11,1016),(12,254),(14,508),(15,127),(17,254),(24,127),(25,508),(26,4),(31,127)]
private def b0wq : List (ℤ × Form) := [(50176,AlphaNonzeroCrossRowTable6412.r2.form),(2040,AlphaNonzeroCrossRowTable6412.r4.form),(4,AlphaNonzeroCrossRowTable6412.r5.form),(-2040,AlphaNonzeroCrossRowTable6412.r6.form),(2798,AlphaNonzeroCrossRowTable6412.r7.form),(254,AlphaNonzeroCrossRowTable6412.r9.form),(1016,AlphaNonzeroCrossRowTable6412.r11.form),(254,AlphaNonzeroCrossRowTable6412.r12.form),(508,AlphaNonzeroCrossRowTable6412.r14.form),(127,AlphaNonzeroCrossRowTable6412.r15.form),(254,AlphaNonzeroCrossRowTable6412.r17.form),(127,AlphaNonzeroCrossRowTable6412.r24.form),(508,AlphaNonzeroCrossRowTable6412.r25.form),(4,AlphaNonzeroCrossRowTable6412.r26.form),(127,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 30702021 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,81083974630454044),(10,648671797043632352),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(20,81083974630454044),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,81083974630454044),(10,648671797043632352),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(20,81083974630454044),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(8,81083974630454044),(9,81083974630454044),(10,324335898521816176),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(23,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r8.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(8,81083974630454044),(9,81083974630454044),(10,324335898521816176),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(23,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r8.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,162167949260908088),(10,486503847782724264),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(24,81083974630454044),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r9.form),(486503847782724264,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,162167949260908088),(10,486503847782724264),(11,648671797043632352),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(19,324335898521816176),(24,81083974630454044),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r9.form),(486503847782724264,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r19.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 21270781401687618738156 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,81083974630454044),(10,162167949260908088),(11,648671797043632352),(12,162167949260908088),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(20,81083974630454044),(25,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r12.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r20.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 21270619233738357830068 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,81083974630454044),(10,162167949260908088),(11,648671797043632352),(12,162167949260908088),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(20,81083974630454044),(25,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r10.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r12.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r20.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 21270619233738357830068 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,15366090008486872314),(1,1033653985018656024),(2,2120267706598367490),(3,27496911659750),(5,-10540916701959025720),(6,13297771839394463216),(8,405419873152270220),(9,81083974630454044),(11,3892030782261794112),(12,973007695565448528),(13,-324335898521816176),(14,1621679492609080880),(15,405419873152270220),(16,324335898521816176),(17,810839746304540440),(21,324335898521816176),(23,1621679492609080880),(25,1621679492609080880),(27,65),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(15366090008486872314,AlphaNonzeroCrossRowTable6412.r0.form),(1033653985018656024,AlphaNonzeroCrossRowTable6412.r1.form),(2120267706598367490,AlphaNonzeroCrossRowTable6412.r2.form),(27496911659750,AlphaNonzeroCrossRowTable6412.r3.form),(-10540916701959025720,AlphaNonzeroCrossRowTable6412.r5.form),(13297771839394463216,AlphaNonzeroCrossRowTable6412.r6.form),(405419873152270220,AlphaNonzeroCrossRowTable6412.r8.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r9.form),(3892030782261794112,AlphaNonzeroCrossRowTable6412.r11.form),(973007695565448528,AlphaNonzeroCrossRowTable6412.r12.form),(-324335898521816176,AlphaNonzeroCrossRowTable6412.r13.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r14.form),(405419873152270220,AlphaNonzeroCrossRowTable6412.r15.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r16.form),(810839746304540440,AlphaNonzeroCrossRowTable6412.r17.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r21.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r23.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 2020184421897068859116 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,15366090008486872314),(1,1033653985018656024),(2,2120267706598367490),(3,27496911659750),(5,-10540916701959025720),(6,13297771839394463216),(8,405419873152270220),(9,405419873152270220),(11,3892030782261794112),(12,810839746304540440),(13,-324335898521816176),(14,1621679492609080880),(15,405419873152270220),(16,324335898521816176),(17,810839746304540440),(22,162167949260908088),(23,1621679492609080880),(25,1621679492609080880),(27,65),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(15366090008486872314,AlphaNonzeroCrossRowTable6412.r0.form),(1033653985018656024,AlphaNonzeroCrossRowTable6412.r1.form),(2120267706598367490,AlphaNonzeroCrossRowTable6412.r2.form),(27496911659750,AlphaNonzeroCrossRowTable6412.r3.form),(-10540916701959025720,AlphaNonzeroCrossRowTable6412.r5.form),(13297771839394463216,AlphaNonzeroCrossRowTable6412.r6.form),(405419873152270220,AlphaNonzeroCrossRowTable6412.r8.form),(405419873152270220,AlphaNonzeroCrossRowTable6412.r9.form),(3892030782261794112,AlphaNonzeroCrossRowTable6412.r11.form),(810839746304540440,AlphaNonzeroCrossRowTable6412.r12.form),(-324335898521816176,AlphaNonzeroCrossRowTable6412.r13.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r14.form),(405419873152270220,AlphaNonzeroCrossRowTable6412.r15.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r16.form),(810839746304540440,AlphaNonzeroCrossRowTable6412.r17.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r22.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r23.form),(1621679492609080880,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 2020184421897068859116 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,162167949260908088),(11,648671797043632352),(12,162167949260908088),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(24,81083974630454044),(25,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r9.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r12.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r24.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 21270619233738357830068 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,757997179297343638),(3,4653323511650),(5,-1783847441869988968),(6,2270351289652713232),(9,162167949260908088),(11,648671797043632352),(12,162167949260908088),(14,324335898521816176),(15,81083974630454044),(17,162167949260908088),(24,81083974630454044),(25,324335898521816176),(27,11),(31,81083974630454044)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,AlphaNonzeroCrossRowTable6412.r0.form),(154966926786430024,AlphaNonzeroCrossRowTable6412.r1.form),(757997179297343638,AlphaNonzeroCrossRowTable6412.r2.form),(4653323511650,AlphaNonzeroCrossRowTable6412.r3.form),(-1783847441869988968,AlphaNonzeroCrossRowTable6412.r5.form),(2270351289652713232,AlphaNonzeroCrossRowTable6412.r6.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r9.form),(648671797043632352,AlphaNonzeroCrossRowTable6412.r11.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r12.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r14.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r15.form),(162167949260908088,AlphaNonzeroCrossRowTable6412.r17.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r24.form),(324335898521816176,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r27.form),(81083974630454044,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 21270619233738357830068 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,7371269784953588),(10,58970158279628704),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(20,7371269784953588),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r20.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,7371269784953588),(10,58970158279628704),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(20,7371269784953588),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r20.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(8,7371269784953588),(9,7371269784953588),(10,29485079139814352),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(23,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r8.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r23.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(8,7371269784953588),(9,7371269784953588),(10,29485079139814352),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(23,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r8.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r23.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,14742539569907176),(10,44227618709721528),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(24,7371269784953588),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r9.form),(44227618709721528,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r24.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,14742539569907176),(10,44227618709721528),(11,58970158279628704),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(19,29485079139814352),(24,7371269784953588),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r9.form),(44227618709721528,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r19.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r24.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 1940395882024302673244 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,7371269784953588),(10,14742539569907176),(11,58970158279628704),(12,14742539569907176),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(20,7371269784953588),(25,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r12.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r20.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r25.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 1940381139484732766068 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,7371269784953588),(10,14742539569907176),(11,58970158279628704),(12,14742539569907176),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(20,7371269784953588),(25,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r9.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r10.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r12.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r20.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r25.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 1940381139484732766068 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,15366127642395279238),(1,1033692855529777178),(2,2122131852112181880),(3,66456597771200),(5,-10540915792483630840),(6,13297770692056272752),(8,405419838172447340),(9,81083967634489468),(11,3892030446455494464),(12,973007611613873616),(13,-324335870537957872),(14,1621679352689789360),(15,405419838172447340),(16,324335870537957872),(17,810839676344894680),(21,324335870537957872),(23,1621679352689789360),(25,1621679352689789360),(28,65),(31,81083967634489468)]
private def b0wq : List (ℤ × Form) := [(15366127642395279238,AlphaNonzeroCrossRowTable6412.r0.form),(1033692855529777178,AlphaNonzeroCrossRowTable6412.r1.form),(2122131852112181880,AlphaNonzeroCrossRowTable6412.r2.form),(66456597771200,AlphaNonzeroCrossRowTable6412.r3.form),(-10540915792483630840,AlphaNonzeroCrossRowTable6412.r5.form),(13297770692056272752,AlphaNonzeroCrossRowTable6412.r6.form),(405419838172447340,AlphaNonzeroCrossRowTable6412.r8.form),(81083967634489468,AlphaNonzeroCrossRowTable6412.r9.form),(3892030446455494464,AlphaNonzeroCrossRowTable6412.r11.form),(973007611613873616,AlphaNonzeroCrossRowTable6412.r12.form),(-324335870537957872,AlphaNonzeroCrossRowTable6412.r13.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r14.form),(405419838172447340,AlphaNonzeroCrossRowTable6412.r15.form),(324335870537957872,AlphaNonzeroCrossRowTable6412.r16.form),(810839676344894680,AlphaNonzeroCrossRowTable6412.r17.form),(324335870537957872,AlphaNonzeroCrossRowTable6412.r21.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r23.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r28.form),(81083967634489468,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 2454946413880636728132 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,15366127642395279238),(1,1033692855529777178),(2,2122131852112181880),(3,66456597771200),(5,-10540915792483630840),(6,13297770692056272752),(8,405419838172447340),(9,405419838172447340),(11,3892030446455494464),(12,810839676344894680),(13,-324335870537957872),(14,1621679352689789360),(15,405419838172447340),(16,324335870537957872),(17,810839676344894680),(22,162167935268978936),(23,1621679352689789360),(25,1621679352689789360),(28,65),(31,81083967634489468)]
private def b0wq : List (ℤ × Form) := [(15366127642395279238,AlphaNonzeroCrossRowTable6412.r0.form),(1033692855529777178,AlphaNonzeroCrossRowTable6412.r1.form),(2122131852112181880,AlphaNonzeroCrossRowTable6412.r2.form),(66456597771200,AlphaNonzeroCrossRowTable6412.r3.form),(-10540915792483630840,AlphaNonzeroCrossRowTable6412.r5.form),(13297770692056272752,AlphaNonzeroCrossRowTable6412.r6.form),(405419838172447340,AlphaNonzeroCrossRowTable6412.r8.form),(405419838172447340,AlphaNonzeroCrossRowTable6412.r9.form),(3892030446455494464,AlphaNonzeroCrossRowTable6412.r11.form),(810839676344894680,AlphaNonzeroCrossRowTable6412.r12.form),(-324335870537957872,AlphaNonzeroCrossRowTable6412.r13.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r14.form),(405419838172447340,AlphaNonzeroCrossRowTable6412.r15.form),(324335870537957872,AlphaNonzeroCrossRowTable6412.r16.form),(810839676344894680,AlphaNonzeroCrossRowTable6412.r17.form),(162167935268978936,AlphaNonzeroCrossRowTable6412.r22.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r23.form),(1621679352689789360,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r28.form),(81083967634489468,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 2454946413880636728132 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,14742539569907176),(11,58970158279628704),(12,14742539569907176),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(24,7371269784953588),(25,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r9.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r12.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r24.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r25.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 1940381139484732766068 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,68937510512266616),(3,1022409196480),(5,-162167935268978936),(6,206395553978700464),(9,14742539569907176),(11,58970158279628704),(12,14742539569907176),(14,29485079139814352),(15,7371269784953588),(17,14742539569907176),(24,7371269784953588),(25,29485079139814352),(28,1),(31,7371269784953588)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,AlphaNonzeroCrossRowTable6412.r0.form),(14088500599546458,AlphaNonzeroCrossRowTable6412.r1.form),(68937510512266616,AlphaNonzeroCrossRowTable6412.r2.form),(1022409196480,AlphaNonzeroCrossRowTable6412.r3.form),(-162167935268978936,AlphaNonzeroCrossRowTable6412.r5.form),(206395553978700464,AlphaNonzeroCrossRowTable6412.r6.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r9.form),(58970158279628704,AlphaNonzeroCrossRowTable6412.r11.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r12.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r14.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r15.form),(14742539569907176,AlphaNonzeroCrossRowTable6412.r17.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r24.form),(29485079139814352,AlphaNonzeroCrossRowTable6412.r25.form),(1,AlphaNonzeroCrossRowTable6412.r28.form),(7371269784953588,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 1940381139484732766068 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,162167949191641112),(10,1297343593533128896),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(20,162167949191641112),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active48 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,162167949191641112),(10,1297343593533128896),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(20,162167949191641112),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active49 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(8,162167949191641112),(9,162167949191641112),(10,648671796766564448),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(23,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r8.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active50 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(8,162167949191641112),(9,162167949191641112),(10,648671796766564448),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(23,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r8.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active51 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,324335898383282224),(10,973007695149846672),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(24,162167949191641112),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r9.form),(973007695149846672,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active52 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,324335898383282224),(10,973007695149846672),(11,1297343593533128896),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(19,648671796766564448),(24,162167949191641112),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r9.form),(973007695149846672,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r19.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active53 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b0w b0wq 42541562785132186012626 x hx h (by decide)
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,162167949191641112),(10,324335898383282224),(11,1297343593533128896),(12,324335898383282224),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(20,162167949191641112),(25,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r12.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r20.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active54 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b0w b0wq 42541238449233802730402 x hx h (by decide)
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,162167949191641112),(10,324335898383282224),(11,1297343593533128896),(12,324335898383282224),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(20,162167949191641112),(25,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r10.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r12.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r20.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active55 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b0w b0wq 42541238449233802730402 x hx h (by decide)
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b0w : Weights := [(0,30732180003847232702),(1,2067307969154391352),(2,4240535411385383130),(3,54993823319500),(5,-21081833394913344560),(6,26595543667429142368),(8,810839745958205560),(9,162167949191641112),(11,7784061561198773376),(12,1946015390299693344),(13,-648671796766564448),(14,3243358983832822240),(15,810839745958205560),(16,648671796766564448),(17,1621679491916411120),(21,648671796766564448),(23,3243358983832822240),(25,3243358983832822240),(29,65),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(30732180003847232702,AlphaNonzeroCrossRowTable6412.r0.form),(2067307969154391352,AlphaNonzeroCrossRowTable6412.r1.form),(4240535411385383130,AlphaNonzeroCrossRowTable6412.r2.form),(54993823319500,AlphaNonzeroCrossRowTable6412.r3.form),(-21081833394913344560,AlphaNonzeroCrossRowTable6412.r5.form),(26595543667429142368,AlphaNonzeroCrossRowTable6412.r6.form),(810839745958205560,AlphaNonzeroCrossRowTable6412.r8.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r9.form),(7784061561198773376,AlphaNonzeroCrossRowTable6412.r11.form),(1946015390299693344,AlphaNonzeroCrossRowTable6412.r12.form),(-648671796766564448,AlphaNonzeroCrossRowTable6412.r13.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r14.form),(810839745958205560,AlphaNonzeroCrossRowTable6412.r15.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r16.form),(1621679491916411120,AlphaNonzeroCrossRowTable6412.r17.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r21.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r23.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active56 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b0w b0wq 4040368841641577136838 x hx h (by decide)
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b0w : Weights := [(0,30732180003847232702),(1,2067307969154391352),(2,4240535411385383130),(3,54993823319500),(5,-21081833394913344560),(6,26595543667429142368),(8,810839745958205560),(9,810839745958205560),(11,7784061561198773376),(12,1621679491916411120),(13,-648671796766564448),(14,3243358983832822240),(15,810839745958205560),(16,648671796766564448),(17,1621679491916411120),(22,324335898383282224),(23,3243358983832822240),(25,3243358983832822240),(29,65),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(30732180003847232702,AlphaNonzeroCrossRowTable6412.r0.form),(2067307969154391352,AlphaNonzeroCrossRowTable6412.r1.form),(4240535411385383130,AlphaNonzeroCrossRowTable6412.r2.form),(54993823319500,AlphaNonzeroCrossRowTable6412.r3.form),(-21081833394913344560,AlphaNonzeroCrossRowTable6412.r5.form),(26595543667429142368,AlphaNonzeroCrossRowTable6412.r6.form),(810839745958205560,AlphaNonzeroCrossRowTable6412.r8.form),(810839745958205560,AlphaNonzeroCrossRowTable6412.r9.form),(7784061561198773376,AlphaNonzeroCrossRowTable6412.r11.form),(1621679491916411120,AlphaNonzeroCrossRowTable6412.r12.form),(-648671796766564448,AlphaNonzeroCrossRowTable6412.r13.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r14.form),(810839745958205560,AlphaNonzeroCrossRowTable6412.r15.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r16.form),(1621679491916411120,AlphaNonzeroCrossRowTable6412.r17.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r22.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r23.form),(3243358983832822240,AlphaNonzeroCrossRowTable6412.r25.form),(65,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active57 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b0w b0wq 4040368841641577136838 x hx h (by decide)
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,324335898383282224),(11,1297343593533128896),(12,324335898383282224),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(24,162167949191641112),(25,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r9.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r12.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r24.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active58 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b0w b0wq 42541238449233802730402 x hx h (by decide)
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,1515994357947144158),(3,9306647023300),(5,-3567694882216104464),(6,4540702577365951136),(9,324335898383282224),(11,1297343593533128896),(12,324335898383282224),(14,648671796766564448),(15,162167949191641112),(17,324335898383282224),(24,162167949191641112),(25,648671796766564448),(29,11),(31,162167949191641112)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,AlphaNonzeroCrossRowTable6412.r0.form),(309933853440493032,AlphaNonzeroCrossRowTable6412.r1.form),(1515994357947144158,AlphaNonzeroCrossRowTable6412.r2.form),(9306647023300,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694882216104464,AlphaNonzeroCrossRowTable6412.r5.form),(4540702577365951136,AlphaNonzeroCrossRowTable6412.r6.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r9.form),(1297343593533128896,AlphaNonzeroCrossRowTable6412.r11.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r12.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r14.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r15.form),(324335898383282224,AlphaNonzeroCrossRowTable6412.r17.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r24.form),(648671796766564448,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r29.form),(162167949191641112,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active59 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b0w b0wq 42541238449233802730402 x hx h (by decide)
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,162167935199711960),(10,1297343481597695680),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(20,162167935199711960),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active60 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,162167935199711960),(10,1297343481597695680),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(20,162167935199711960),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r20.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active61 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(8,162167935199711960),(9,162167935199711960),(10,648671740798847840),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(23,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r8.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active62 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(8,162167935199711960),(9,162167935199711960),(10,648671740798847840),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(23,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r8.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r23.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active63 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,324335870399423920),(10,973007611198271760),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(24,162167935199711960),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r9.form),(973007611198271760,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active64 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,324335870399423920),(10,973007611198271760),(11,1297343481597695680),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(19,648671740798847840),(24,162167935199711960),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r9.form),(973007611198271760,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r19.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r24.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active65 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b0w b0wq 42688709386291607347682 x hx h (by decide)
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,162167935199711960),(10,324335870399423920),(11,1297343481597695680),(12,324335870399423920),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(20,162167935199711960),(25,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r12.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r20.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b0w b0wq 42688385050421207923762 x hx h (by decide)
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,162167935199711960),(10,324335870399423920),(11,1297343481597695680),(12,324335870399423920),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(20,162167935199711960),(25,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r10.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r12.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r20.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b0w b0wq 42688385050421207923762 x hx h (by decide)
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b0w : Weights := [(0,6146451054332809310),(1,413477142035326732),(2,848852740482602382),(3,26582639108480),(5,-4216366315192510960),(6,5319108274550552288),(8,162167935199711960),(9,32433587039942392),(11,1556812177917234816),(12,389203044479308704),(13,-129734348159769568),(14,648671740798847840),(15,162167935199711960),(16,129734348159769568),(17,324335870399423920),(21,129734348159769568),(23,648671740798847840),(25,648671740798847840),(30,13),(31,32433587039942392)]
private def b0wq : List (ℤ × Form) := [(6146451054332809310,AlphaNonzeroCrossRowTable6412.r0.form),(413477142035326732,AlphaNonzeroCrossRowTable6412.r1.form),(848852740482602382,AlphaNonzeroCrossRowTable6412.r2.form),(26582639108480,AlphaNonzeroCrossRowTable6412.r3.form),(-4216366315192510960,AlphaNonzeroCrossRowTable6412.r5.form),(5319108274550552288,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r8.form),(32433587039942392,AlphaNonzeroCrossRowTable6412.r9.form),(1556812177917234816,AlphaNonzeroCrossRowTable6412.r11.form),(389203044479308704,AlphaNonzeroCrossRowTable6412.r12.form),(-129734348159769568,AlphaNonzeroCrossRowTable6412.r13.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(129734348159769568,AlphaNonzeroCrossRowTable6412.r16.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(129734348159769568,AlphaNonzeroCrossRowTable6412.r21.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r23.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(13,AlphaNonzeroCrossRowTable6412.r30.form),(32433587039942392,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active68 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b0w b0wq 981978565121742574974 x hx h (by decide)
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b0w : Weights := [(0,6146451054332809310),(1,413477142035326732),(2,848852740482602382),(3,26582639108480),(5,-4216366315192510960),(6,5319108274550552288),(8,162167935199711960),(9,162167935199711960),(11,1556812177917234816),(12,324335870399423920),(13,-129734348159769568),(14,648671740798847840),(15,162167935199711960),(16,129734348159769568),(17,324335870399423920),(22,64867174079884784),(23,648671740798847840),(25,648671740798847840),(30,13),(31,32433587039942392)]
private def b0wq : List (ℤ × Form) := [(6146451054332809310,AlphaNonzeroCrossRowTable6412.r0.form),(413477142035326732,AlphaNonzeroCrossRowTable6412.r1.form),(848852740482602382,AlphaNonzeroCrossRowTable6412.r2.form),(26582639108480,AlphaNonzeroCrossRowTable6412.r3.form),(-4216366315192510960,AlphaNonzeroCrossRowTable6412.r5.form),(5319108274550552288,AlphaNonzeroCrossRowTable6412.r6.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r8.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r9.form),(1556812177917234816,AlphaNonzeroCrossRowTable6412.r11.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r12.form),(-129734348159769568,AlphaNonzeroCrossRowTable6412.r13.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(129734348159769568,AlphaNonzeroCrossRowTable6412.r16.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(64867174079884784,AlphaNonzeroCrossRowTable6412.r22.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r23.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(13,AlphaNonzeroCrossRowTable6412.r30.form),(32433587039942392,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active69 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b0w b0wq 981978565121742574974 x hx h (by decide)
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,324335870399423920),(11,1297343481597695680),(12,324335870399423920),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(24,162167935199711960),(25,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r9.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r12.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r24.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active70 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b0w b0wq 42688385050421207923762 x hx h (by decide)
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,1516625230622322434),(3,22493002322560),(5,-3567694574393663120),(6,4540702185591934880),(9,324335870399423920),(11,1297343481597695680),(12,324335870399423920),(14,648671740798847840),(15,162167935199711960),(17,324335870399423920),(24,162167935199711960),(25,648671740798847840),(30,11),(31,162167935199711960)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,AlphaNonzeroCrossRowTable6412.r0.form),(309947013057655060,AlphaNonzeroCrossRowTable6412.r1.form),(1516625230622322434,AlphaNonzeroCrossRowTable6412.r2.form),(22493002322560,AlphaNonzeroCrossRowTable6412.r3.form),(-3567694574393663120,AlphaNonzeroCrossRowTable6412.r5.form),(4540702185591934880,AlphaNonzeroCrossRowTable6412.r6.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r9.form),(1297343481597695680,AlphaNonzeroCrossRowTable6412.r11.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r12.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r14.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r15.form),(324335870399423920,AlphaNonzeroCrossRowTable6412.r17.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r24.form),(648671740798847840,AlphaNonzeroCrossRowTable6412.r25.form),(11,AlphaNonzeroCrossRowTable6412.r30.form),(162167935199711960,AlphaNonzeroCrossRowTable6412.r31.form)]
private theorem b0w_scan : scanOk active71 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b0w b0wq 42688385050421207923762 x hx h (by decide)
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case71
end alphaNonzeroCross6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaNonzeroCross

-- merged module BetaKernelAlphaNonzeroCrossRows
section Merged_BetaKernelAlphaNonzeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
open AlphaNonzeroCrossRowTable6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((135452963 : ℚ) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((140695838 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(894668905320728047120792 : ℚ)) + ((162167949260908088 : ℚ) * (x 2)) + ((440982489967405162 : ℚ) * (x 4)) + ((220483474221740296 : ℚ) * (x 5)) + ((-(166971818988835070 : ℚ)) * (x 6)) + ((423029410150 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(894662139479549780448992 : ℚ)) + ((162167935268978936 : ℚ) * (x 2)) + ((440983051299254646 : ℚ) * (x 4)) + ((220484054578246922 : ℚ) * (x 5)) + ((-(166943122606248200 : ℚ)) * (x 6)) + ((1022409196480 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1789337809877180816991458 : ℚ)) + ((324335898383282224 : ℚ) * (x 2)) + ((881964979558098078 : ℚ) * (x 4)) + ((440966948255131288 : ℚ) * (x 5)) + ((-(333943637835033766 : ℚ)) * (x 6)) + ((846058820300 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1789324278194824283647858 : ℚ)) + ((324335870399423920 : ℚ) * (x 2)) + ((881966102221797046 : ℚ) * (x 4)) + ((440968108968144540 : ℚ) * (x 5)) + ((-(333886245069860026 : ℚ)) * (x 6)) + ((2044818392960 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 19)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaNonzeroCross6412.Holds x 31 := by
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
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact e31
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact e31
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case48.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active48,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case49.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active49,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case50.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active50,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case51.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active51,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case52.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active52,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case53.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active53,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case54.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active54,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case55.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active55,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case56.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active56,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case57.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active57,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case58.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active58,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case59.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active59,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case60.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active60,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case61.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active61,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case62.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active62,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case63.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active63,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case64.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active64,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case65.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active65,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case66.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active66,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case67.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active67,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case68.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active68,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case69.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active69,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case70.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active70,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCross6412.case71.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCross6412.active71,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCross6412.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.alphaNonzeroCross6412.Holds x i.val by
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
  have e31 : BetaKernel.alphaNonzeroCross6412.Holds x 31 := predicate31 x hx source.row31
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412

end Merged_BetaKernelAlphaNonzeroCrossRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  classical
  by_contra no
  simp only [PriceFailure,not_or] at no
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := no
  unfold Predicate18 at h₁
  unfold Predicate26 at h₂
  unfold Predicate27 at h₃
  unfold Predicate28 at h₄
  unfold Predicate29 at h₅
  unfold Predicate30 at h₆
  rw [ha,hb,hc,he] at h₁
  rw [hw,ha,hb,hc,he] at h₂ h₃ h₄ h₅ h₆
  have lift_nonneg (z : ℤ) (h : (0:ℚ) ≤ z) : 0 ≤ z := by exact_mod_cast h
  apply unpaid
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₁]
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
