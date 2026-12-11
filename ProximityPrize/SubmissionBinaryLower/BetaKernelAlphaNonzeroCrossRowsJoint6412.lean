import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaNonzeroCross
section Merged_BetaKernelAlphaNonzeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaNonzeroCrossRowTableJoint6412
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
def r18 : Row := ⟨(n 124404419 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n 0 (n (-472) z z) (n 6360 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r22 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r23 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r24 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 129647294 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n (-1) (n (-472) z z) (n 6360 z z))), .lt⟩
def r27 : Row := ⟨(n (-698165851770936313454724) (n 0 (n 0 (n 337035478660 z z) z) (n 172062380156618848 z z)) (n 126549558239940942 (n 344137850645823496 z z) (n (-132226848912370408) z z))), .le⟩
def r28 : Row := ⟨(n (-698160439783144723142382) (n 0 (n 0 (n 814632428936 z z) z) (n 172062841376425386 z z)) (n 126549546194681346 (n 344138295487208242 z z) (n (-132207456342103400) z z))), .le⟩
def r29 : Row := ⟨(n (-1396331702883928609971498) (n 0 (n 0 (n 674070957320 z z) z) (n 344124760151087758 z z)) (n 253099116360621888 (n 688275700967334462 z z) (n (-264453697700131708) z z))), .le⟩
def r30 : Row := ⟨(n (-1396320878908345429346814) (n 0 (n 0 (n 1629264857872 z z) z) (n 344125682590700834 z z)) (n 253099092270102696 (n 688276590650103954 z z) (n (-264414912559597692) z z))), .le⟩
def r31 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
end AlphaNonzeroCrossRowTableJoint6412
namespace alphaNonzeroCrossJoint6412
open AlphaNonzeroCrossRowTableJoint6412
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
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,59),(10,472),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(20,59),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(472,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(59,AlphaNonzeroCrossRowTableJoint6412.r20.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,59),(10,472),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(20,59),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(472,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(59,AlphaNonzeroCrossRowTableJoint6412.r20.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(8,59),(9,59),(10,236),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(23,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r8.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(236,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(236,AlphaNonzeroCrossRowTableJoint6412.r23.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(8,59),(9,59),(10,236),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(23,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r8.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(236,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(236,AlphaNonzeroCrossRowTableJoint6412.r23.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,118),(10,354),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(24,59),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(118,AlphaNonzeroCrossRowTableJoint6412.r9.form),(354,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(59,AlphaNonzeroCrossRowTableJoint6412.r24.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,118),(10,354),(11,472),(14,236),(15,59),(17,118),(18,2),(19,236),(24,59),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(118,AlphaNonzeroCrossRowTableJoint6412.r9.form),(354,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r19.form),(59,AlphaNonzeroCrossRowTableJoint6412.r24.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 12347281 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,59),(10,118),(11,472),(12,118),(14,236),(15,59),(17,118),(18,2),(20,59),(25,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(118,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(118,AlphaNonzeroCrossRowTableJoint6412.r12.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(59,AlphaNonzeroCrossRowTableJoint6412.r20.form),(236,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 12347163 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,59),(10,118),(11,472),(12,118),(14,236),(15,59),(17,118),(18,2),(20,59),(25,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(118,AlphaNonzeroCrossRowTableJoint6412.r10.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(118,AlphaNonzeroCrossRowTableJoint6412.r12.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(59,AlphaNonzeroCrossRowTableJoint6412.r20.form),(236,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 12347163 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,102752),(4,5664),(6,-5664),(7,7670),(8,295),(9,59),(11,2832),(12,708),(13,-236),(14,1180),(15,295),(16,236),(17,590),(18,12),(21,236),(23,1180),(25,1180),(31,59)]
private def b0wq : List (ℤ × Form) := [(102752,AlphaNonzeroCrossRowTableJoint6412.r2.form),(5664,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-5664,AlphaNonzeroCrossRowTableJoint6412.r6.form),(7670,AlphaNonzeroCrossRowTableJoint6412.r7.form),(295,AlphaNonzeroCrossRowTableJoint6412.r8.form),(59,AlphaNonzeroCrossRowTableJoint6412.r9.form),(2832,AlphaNonzeroCrossRowTableJoint6412.r11.form),(708,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-236,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r14.form),(295,AlphaNonzeroCrossRowTableJoint6412.r15.form),(236,AlphaNonzeroCrossRowTableJoint6412.r16.form),(590,AlphaNonzeroCrossRowTableJoint6412.r17.form),(12,AlphaNonzeroCrossRowTableJoint6412.r18.form),(236,AlphaNonzeroCrossRowTableJoint6412.r21.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 1488375 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,102752),(4,5664),(6,-5664),(7,7670),(8,295),(9,295),(11,2832),(12,590),(13,-236),(14,1180),(15,295),(16,236),(17,590),(18,12),(22,118),(23,1180),(25,1180),(31,59)]
private def b0wq : List (ℤ × Form) := [(102752,AlphaNonzeroCrossRowTableJoint6412.r2.form),(5664,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-5664,AlphaNonzeroCrossRowTableJoint6412.r6.form),(7670,AlphaNonzeroCrossRowTableJoint6412.r7.form),(295,AlphaNonzeroCrossRowTableJoint6412.r8.form),(295,AlphaNonzeroCrossRowTableJoint6412.r9.form),(2832,AlphaNonzeroCrossRowTableJoint6412.r11.form),(590,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-236,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r14.form),(295,AlphaNonzeroCrossRowTableJoint6412.r15.form),(236,AlphaNonzeroCrossRowTableJoint6412.r16.form),(590,AlphaNonzeroCrossRowTableJoint6412.r17.form),(12,AlphaNonzeroCrossRowTableJoint6412.r18.form),(118,AlphaNonzeroCrossRowTableJoint6412.r22.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1180,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 1488375 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,118),(11,472),(12,118),(14,236),(15,59),(17,118),(18,2),(24,59),(25,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(118,AlphaNonzeroCrossRowTableJoint6412.r9.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(118,AlphaNonzeroCrossRowTableJoint6412.r12.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(59,AlphaNonzeroCrossRowTableJoint6412.r24.form),(236,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 12347163 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,17440),(4,944),(6,-944),(7,1298),(9,118),(11,472),(12,118),(14,236),(15,59),(17,118),(18,2),(24,59),(25,236),(31,59)]
private def b0wq : List (ℤ × Form) := [(17440,AlphaNonzeroCrossRowTableJoint6412.r2.form),(944,AlphaNonzeroCrossRowTableJoint6412.r4.form),(-944,AlphaNonzeroCrossRowTableJoint6412.r6.form),(1298,AlphaNonzeroCrossRowTableJoint6412.r7.form),(118,AlphaNonzeroCrossRowTableJoint6412.r9.form),(472,AlphaNonzeroCrossRowTableJoint6412.r11.form),(118,AlphaNonzeroCrossRowTableJoint6412.r12.form),(236,AlphaNonzeroCrossRowTableJoint6412.r14.form),(59,AlphaNonzeroCrossRowTableJoint6412.r15.form),(118,AlphaNonzeroCrossRowTableJoint6412.r17.form),(2,AlphaNonzeroCrossRowTableJoint6412.r18.form),(59,AlphaNonzeroCrossRowTableJoint6412.r24.form),(236,AlphaNonzeroCrossRowTableJoint6412.r25.form),(59,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 12347163 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,235),(10,1880),(11,1880),(14,940),(15,235),(17,470),(19,940),(20,235),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(235,AlphaNonzeroCrossRowTableJoint6412.r20.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,235),(10,1880),(11,1880),(14,940),(15,235),(17,470),(19,940),(20,235),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(235,AlphaNonzeroCrossRowTableJoint6412.r20.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(8,235),(9,235),(10,940),(11,1880),(14,940),(15,235),(17,470),(19,940),(23,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r8.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(940,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(940,AlphaNonzeroCrossRowTableJoint6412.r23.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(8,235),(9,235),(10,940),(11,1880),(14,940),(15,235),(17,470),(19,940),(23,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r8.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(940,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(940,AlphaNonzeroCrossRowTableJoint6412.r23.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,470),(10,1410),(11,1880),(14,940),(15,235),(17,470),(19,940),(24,235),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(470,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1410,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(235,AlphaNonzeroCrossRowTableJoint6412.r24.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,470),(10,1410),(11,1880),(14,940),(15,235),(17,470),(19,940),(24,235),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(470,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1410,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r19.form),(235,AlphaNonzeroCrossRowTableJoint6412.r24.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 49164835 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,235),(10,470),(11,1880),(12,470),(14,940),(15,235),(17,470),(20,235),(25,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(470,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(470,AlphaNonzeroCrossRowTableJoint6412.r12.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(235,AlphaNonzeroCrossRowTableJoint6412.r20.form),(940,AlphaNonzeroCrossRowTableJoint6412.r25.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 49164365 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,235),(10,470),(11,1880),(12,470),(14,940),(15,235),(17,470),(20,235),(25,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(470,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(470,AlphaNonzeroCrossRowTableJoint6412.r12.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(235,AlphaNonzeroCrossRowTableJoint6412.r20.form),(940,AlphaNonzeroCrossRowTableJoint6412.r25.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 49164365 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(2,410848),(4,22656),(5,48),(6,-22656),(7,30598),(8,1175),(9,235),(11,11280),(12,2820),(13,-940),(14,4700),(15,1175),(16,940),(17,2350),(21,940),(23,4700),(25,4700),(26,48),(31,235)]
private def b0wq : List (ℤ × Form) := [(410848,AlphaNonzeroCrossRowTableJoint6412.r2.form),(22656,AlphaNonzeroCrossRowTableJoint6412.r4.form),(48,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-22656,AlphaNonzeroCrossRowTableJoint6412.r6.form),(30598,AlphaNonzeroCrossRowTableJoint6412.r7.form),(1175,AlphaNonzeroCrossRowTableJoint6412.r8.form),(235,AlphaNonzeroCrossRowTableJoint6412.r9.form),(11280,AlphaNonzeroCrossRowTableJoint6412.r11.form),(2820,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-940,AlphaNonzeroCrossRowTableJoint6412.r13.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r14.form),(1175,AlphaNonzeroCrossRowTableJoint6412.r15.form),(940,AlphaNonzeroCrossRowTableJoint6412.r16.form),(2350,AlphaNonzeroCrossRowTableJoint6412.r17.form),(940,AlphaNonzeroCrossRowTableJoint6412.r21.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r23.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r25.form),(48,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 5838195 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(2,410848),(4,22656),(5,48),(6,-22656),(7,30598),(8,1175),(9,1175),(11,11280),(12,2350),(13,-940),(14,4700),(15,1175),(16,940),(17,2350),(22,470),(23,4700),(25,4700),(26,48),(31,235)]
private def b0wq : List (ℤ × Form) := [(410848,AlphaNonzeroCrossRowTableJoint6412.r2.form),(22656,AlphaNonzeroCrossRowTableJoint6412.r4.form),(48,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-22656,AlphaNonzeroCrossRowTableJoint6412.r6.form),(30598,AlphaNonzeroCrossRowTableJoint6412.r7.form),(1175,AlphaNonzeroCrossRowTableJoint6412.r8.form),(1175,AlphaNonzeroCrossRowTableJoint6412.r9.form),(11280,AlphaNonzeroCrossRowTableJoint6412.r11.form),(2350,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-940,AlphaNonzeroCrossRowTableJoint6412.r13.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r14.form),(1175,AlphaNonzeroCrossRowTableJoint6412.r15.form),(940,AlphaNonzeroCrossRowTableJoint6412.r16.form),(2350,AlphaNonzeroCrossRowTableJoint6412.r17.form),(470,AlphaNonzeroCrossRowTableJoint6412.r22.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r23.form),(4700,AlphaNonzeroCrossRowTableJoint6412.r25.form),(48,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 5838195 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,470),(11,1880),(12,470),(14,940),(15,235),(17,470),(24,235),(25,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(470,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(470,AlphaNonzeroCrossRowTableJoint6412.r12.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(235,AlphaNonzeroCrossRowTableJoint6412.r24.form),(940,AlphaNonzeroCrossRowTableJoint6412.r25.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 49164365 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(2,69728),(4,3776),(5,8),(6,-3776),(7,5178),(9,470),(11,1880),(12,470),(14,940),(15,235),(17,470),(24,235),(25,940),(26,8),(31,235)]
private def b0wq : List (ℤ × Form) := [(69728,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3776,AlphaNonzeroCrossRowTableJoint6412.r4.form),(8,AlphaNonzeroCrossRowTableJoint6412.r5.form),(-3776,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5178,AlphaNonzeroCrossRowTableJoint6412.r7.form),(470,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1880,AlphaNonzeroCrossRowTableJoint6412.r11.form),(470,AlphaNonzeroCrossRowTableJoint6412.r12.form),(940,AlphaNonzeroCrossRowTableJoint6412.r14.form),(235,AlphaNonzeroCrossRowTableJoint6412.r15.form),(470,AlphaNonzeroCrossRowTableJoint6412.r17.form),(235,AlphaNonzeroCrossRowTableJoint6412.r24.form),(940,AlphaNonzeroCrossRowTableJoint6412.r25.form),(8,AlphaNonzeroCrossRowTableJoint6412.r26.form),(235,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 49164365 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,63274779119970471),(10,506198232959763768),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(20,63274779119970471),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,63274779119970471),(10,506198232959763768),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(20,63274779119970471),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(8,63274779119970471),(9,63274779119970471),(10,253099116479881884),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(23,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r8.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(8,63274779119970471),(9,63274779119970471),(10,253099116479881884),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(23,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r8.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,126549558239940942),(10,379648674719822826),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(24,63274779119970471),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r9.form),(379648674719822826,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,126549558239940942),(10,379648674719822826),(11,506198232959763768),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(19,253099116479881884),(24,63274779119970471),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r9.form),(379648674719822826,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r19.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 16587380258191439553873 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,63274779119970471),(10,126549558239940942),(11,506198232959763768),(12,126549558239940942),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(20,63274779119970471),(25,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r12.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r20.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 16587253708633199612931 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,63274779119970471),(10,126549558239940942),(11,506198232959763768),(12,126549558239940942),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(20,63274779119970471),(25,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r10.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r12.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r20.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 16587253708633199612931 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,11991896516303369996),(1,806990934505067876),(2,1529219479891198840),(3,21907306112900),(5,-8225721285596161230),(6,10377063775675157244),(8,316373895599852355),(9,63274779119970471),(11,3037189397758582608),(12,759297349439645652),(13,-253099116479881884),(14,1265495582399409420),(15,316373895599852355),(16,253099116479881884),(17,632747791199704710),(21,253099116479881884),(23,1265495582399409420),(25,1265495582399409420),(27,65),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(11991896516303369996,AlphaNonzeroCrossRowTableJoint6412.r0.form),(806990934505067876,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1529219479891198840,AlphaNonzeroCrossRowTableJoint6412.r2.form),(21907306112900,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-8225721285596161230,AlphaNonzeroCrossRowTableJoint6412.r5.form),(10377063775675157244,AlphaNonzeroCrossRowTableJoint6412.r6.form),(316373895599852355,AlphaNonzeroCrossRowTableJoint6412.r8.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r9.form),(3037189397758582608,AlphaNonzeroCrossRowTableJoint6412.r11.form),(759297349439645652,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r14.form),(316373895599852355,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r16.form),(632747791199704710,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r21.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 1508459811488751911229 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,11991896516303369996),(1,806990934505067876),(2,1529219479891198840),(3,21907306112900),(5,-8225721285596161230),(6,10377063775675157244),(8,316373895599852355),(9,316373895599852355),(11,3037189397758582608),(12,632747791199704710),(13,-253099116479881884),(14,1265495582399409420),(15,316373895599852355),(16,253099116479881884),(17,632747791199704710),(22,126549558239940942),(23,1265495582399409420),(25,1265495582399409420),(27,65),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(11991896516303369996,AlphaNonzeroCrossRowTableJoint6412.r0.form),(806990934505067876,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1529219479891198840,AlphaNonzeroCrossRowTableJoint6412.r2.form),(21907306112900,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-8225721285596161230,AlphaNonzeroCrossRowTableJoint6412.r5.form),(10377063775675157244,AlphaNonzeroCrossRowTableJoint6412.r6.form),(316373895599852355,AlphaNonzeroCrossRowTableJoint6412.r8.form),(316373895599852355,AlphaNonzeroCrossRowTableJoint6412.r9.form),(3037189397758582608,AlphaNonzeroCrossRowTableJoint6412.r11.form),(632747791199704710,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r14.form),(316373895599852355,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r16.form),(632747791199704710,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r22.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1265495582399409420,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 1508459811488751911229 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,126549558239940942),(11,506198232959763768),(12,126549558239940942),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(24,63274779119970471),(25,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r12.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r24.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 16587253708633199612931 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,2013822541744885268),(1,120992366363634140),(2,570297593802980584),(3,3707390265260),(5,-1392045140639350362),(6,1771693815359173188),(9,126549558239940942),(11,506198232959763768),(12,126549558239940942),(14,253099116479881884),(15,63274779119970471),(17,126549558239940942),(24,63274779119970471),(25,253099116479881884),(27,11),(31,63274779119970471)]
private def b0wq : List (ℤ × Form) := [(2013822541744885268,AlphaNonzeroCrossRowTableJoint6412.r0.form),(120992366363634140,AlphaNonzeroCrossRowTableJoint6412.r1.form),(570297593802980584,AlphaNonzeroCrossRowTableJoint6412.r2.form),(3707390265260,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-1392045140639350362,AlphaNonzeroCrossRowTableJoint6412.r5.form),(1771693815359173188,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232959763768,AlphaNonzeroCrossRowTableJoint6412.r11.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r12.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r14.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r15.form),(126549558239940942,AlphaNonzeroCrossRowTableJoint6412.r17.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r24.form),(253099116479881884,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r27.form),(63274779119970471,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 16587253708633199612931 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,5752252099758243),(10,46018016798065944),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(20,5752252099758243),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r20.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,5752252099758243),(10,46018016798065944),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(20,5752252099758243),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r20.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(8,5752252099758243),(9,5752252099758243),(10,23009008399032972),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(23,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r8.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(8,5752252099758243),(9,5752252099758243),(10,23009008399032972),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(23,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r8.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,11504504199516486),(10,34513512598549458),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(24,5752252099758243),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r9.form),(34513512598549458,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r24.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,11504504199516486),(10,34513512598549458),(11,46018016798065944),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(19,23009008399032972),(24,5752252099758243),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r9.form),(34513512598549458,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r19.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r24.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 1513289051167925327139 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,5752252099758243),(10,11504504199516486),(11,46018016798065944),(12,11504504199516486),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(20,5752252099758243),(25,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r12.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r20.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r25.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 1513277546663725810653 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,5752252099758243),(10,11504504199516486),(11,46018016798065944),(12,11504504199516486),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(20,5752252099758243),(25,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r9.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r10.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r12.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r20.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r25.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 1513277546663725810653 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,11991926418704665358),(1,807021901503779718),(2,1530479033337786680),(3,52951107880840),(5,-8225720502654287490),(6,10377062787963870372),(8,316373865486703365),(9,63274773097340673),(11,3037189108672352304),(12,759297277168088076),(13,-253099092389362692),(14,1265495461946813460),(15,316373865486703365),(16,253099092389362692),(17,632747730973406730),(21,253099092389362692),(23,1265495461946813460),(25,1265495461946813460),(28,65),(31,63274773097340673)]
private def b0wq : List (ℤ × Form) := [(11991926418704665358,AlphaNonzeroCrossRowTableJoint6412.r0.form),(807021901503779718,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1530479033337786680,AlphaNonzeroCrossRowTableJoint6412.r2.form),(52951107880840,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-8225720502654287490,AlphaNonzeroCrossRowTableJoint6412.r5.form),(10377062787963870372,AlphaNonzeroCrossRowTableJoint6412.r6.form),(316373865486703365,AlphaNonzeroCrossRowTableJoint6412.r8.form),(63274773097340673,AlphaNonzeroCrossRowTableJoint6412.r9.form),(3037189108672352304,AlphaNonzeroCrossRowTableJoint6412.r11.form),(759297277168088076,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-253099092389362692,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r14.form),(316373865486703365,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092389362692,AlphaNonzeroCrossRowTableJoint6412.r16.form),(632747730973406730,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099092389362692,AlphaNonzeroCrossRowTableJoint6412.r21.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r28.form),(63274773097340673,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 1855919433918601606377 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,11991926418704665358),(1,807021901503779718),(2,1530479033337786680),(3,52951107880840),(5,-8225720502654287490),(6,10377062787963870372),(8,316373865486703365),(9,316373865486703365),(11,3037189108672352304),(12,632747730973406730),(13,-253099092389362692),(14,1265495461946813460),(15,316373865486703365),(16,253099092389362692),(17,632747730973406730),(22,126549546194681346),(23,1265495461946813460),(25,1265495461946813460),(28,65),(31,63274773097340673)]
private def b0wq : List (ℤ × Form) := [(11991926418704665358,AlphaNonzeroCrossRowTableJoint6412.r0.form),(807021901503779718,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1530479033337786680,AlphaNonzeroCrossRowTableJoint6412.r2.form),(52951107880840,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-8225720502654287490,AlphaNonzeroCrossRowTableJoint6412.r5.form),(10377062787963870372,AlphaNonzeroCrossRowTableJoint6412.r6.form),(316373865486703365,AlphaNonzeroCrossRowTableJoint6412.r8.form),(316373865486703365,AlphaNonzeroCrossRowTableJoint6412.r9.form),(3037189108672352304,AlphaNonzeroCrossRowTableJoint6412.r11.form),(632747730973406730,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-253099092389362692,AlphaNonzeroCrossRowTableJoint6412.r13.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r14.form),(316373865486703365,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092389362692,AlphaNonzeroCrossRowTableJoint6412.r16.form),(632747730973406730,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r22.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r23.form),(1265495461946813460,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r28.form),(63274773097340673,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 1855919433918601606377 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,11504504199516486),(11,46018016798065944),(12,11504504199516486),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(24,5752252099758243),(25,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r9.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r12.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r24.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r25.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 1513277546663725810653 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,183075236693977438),(1,10999782583194582),(2,51864610850160376),(3,814632428936),(5,-126549546194681346),(6,161063058793230804),(9,11504504199516486),(11,46018016798065944),(12,11504504199516486),(14,23009008399032972),(15,5752252099758243),(17,11504504199516486),(24,5752252099758243),(25,23009008399032972),(28,1),(31,5752252099758243)]
private def b0wq : List (ℤ × Form) := [(183075236693977438,AlphaNonzeroCrossRowTableJoint6412.r0.form),(10999782583194582,AlphaNonzeroCrossRowTableJoint6412.r1.form),(51864610850160376,AlphaNonzeroCrossRowTableJoint6412.r2.form),(814632428936,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-126549546194681346,AlphaNonzeroCrossRowTableJoint6412.r5.form),(161063058793230804,AlphaNonzeroCrossRowTableJoint6412.r6.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r9.form),(46018016798065944,AlphaNonzeroCrossRowTableJoint6412.r11.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r12.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r14.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r15.form),(11504504199516486,AlphaNonzeroCrossRowTableJoint6412.r17.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r24.form),(23009008399032972,AlphaNonzeroCrossRowTableJoint6412.r25.form),(1,AlphaNonzeroCrossRowTableJoint6412.r28.form),(5752252099758243,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 1513277546663725810653 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,126549558180310944),(10,1012396465442487552),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(20,126549558180310944),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active48 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,126549558180310944),(10,1012396465442487552),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(20,126549558180310944),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active49 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(8,126549558180310944),(9,126549558180310944),(10,506198232721243776),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(23,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active50 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(8,126549558180310944),(9,126549558180310944),(10,506198232721243776),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(23,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active51 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,253099116360621888),(10,759297349081865664),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(24,126549558180310944),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r9.form),(759297349081865664,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active52 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,253099116360621888),(10,759297349081865664),(11,1012396465442487552),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(19,506198232721243776),(24,126549558180310944),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r9.form),(759297349081865664,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active53 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b0w b0wq 33174760500687345084690 x hx h (by decide)
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,126549558180310944),(10,253099116360621888),(11,1012396465442487552),(12,253099116360621888),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(20,126549558180310944),(25,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r20.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active54 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b0w b0wq 33174507401570984462802 x hx h (by decide)
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,126549558180310944),(10,253099116360621888),(11,1012396465442487552),(12,253099116360621888),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(20,126549558180310944),(25,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r20.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active55 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b0w b0wq 33174507401570984462802 x hx h (by decide)
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b0w : Weights := [(0,23983793021305745214),(1,1613981868249709454),(2,3058438958341190020),(3,43814612225800),(5,-16451442563440422720),(6,20754127541570994816),(8,632747790901554720),(9,126549558180310944),(11,6074378792654925312),(12,1518594698163731328),(13,-506198232721243776),(14,2530991163606218880),(15,632747790901554720),(16,506198232721243776),(17,1265495581803109440),(21,506198232721243776),(23,2530991163606218880),(25,2530991163606218880),(29,65),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(23983793021305745214,AlphaNonzeroCrossRowTableJoint6412.r0.form),(1613981868249709454,AlphaNonzeroCrossRowTableJoint6412.r1.form),(3058438958341190020,AlphaNonzeroCrossRowTableJoint6412.r2.form),(43814612225800,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-16451442563440422720,AlphaNonzeroCrossRowTableJoint6412.r5.form),(20754127541570994816,AlphaNonzeroCrossRowTableJoint6412.r6.form),(632747790901554720,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r9.form),(6074378792654925312,AlphaNonzeroCrossRowTableJoint6412.r11.form),(1518594698163731328,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r13.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r14.form),(632747790901554720,AlphaNonzeroCrossRowTableJoint6412.r15.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r16.form),(1265495581803109440,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r21.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r23.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active56 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b0w b0wq 3016919621179956070326 x hx h (by decide)
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b0w : Weights := [(0,23983793021305745214),(1,1613981868249709454),(2,3058438958341190020),(3,43814612225800),(5,-16451442563440422720),(6,20754127541570994816),(8,632747790901554720),(9,632747790901554720),(11,6074378792654925312),(12,1265495581803109440),(13,-506198232721243776),(14,2530991163606218880),(15,632747790901554720),(16,506198232721243776),(17,1265495581803109440),(22,253099116360621888),(23,2530991163606218880),(25,2530991163606218880),(29,65),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(23983793021305745214,AlphaNonzeroCrossRowTableJoint6412.r0.form),(1613981868249709454,AlphaNonzeroCrossRowTableJoint6412.r1.form),(3058438958341190020,AlphaNonzeroCrossRowTableJoint6412.r2.form),(43814612225800,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-16451442563440422720,AlphaNonzeroCrossRowTableJoint6412.r5.form),(20754127541570994816,AlphaNonzeroCrossRowTableJoint6412.r6.form),(632747790901554720,AlphaNonzeroCrossRowTableJoint6412.r8.form),(632747790901554720,AlphaNonzeroCrossRowTableJoint6412.r9.form),(6074378792654925312,AlphaNonzeroCrossRowTableJoint6412.r11.form),(1265495581803109440,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r13.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r14.form),(632747790901554720,AlphaNonzeroCrossRowTableJoint6412.r15.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r16.form),(1265495581803109440,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r22.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r23.form),(2530991163606218880,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active57 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b0w b0wq 3016919621179956070326 x hx h (by decide)
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,253099116360621888),(11,1012396465442487552),(12,253099116360621888),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(24,126549558180310944),(25,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r24.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active58 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b0w b0wq 33174507401570984462802 x hx h (by decide)
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b0w : Weights := [(0,4027645081591972650),(1,241984732613258906),(2,1140595187068501420),(3,7414780530520),(5,-2784090279966840768),(6,3543387629048706432),(9,253099116360621888),(11,1012396465442487552),(12,253099116360621888),(14,506198232721243776),(15,126549558180310944),(17,253099116360621888),(24,126549558180310944),(25,506198232721243776),(29,11),(31,126549558180310944)]
private def b0wq : List (ℤ × Form) := [(4027645081591972650,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241984732613258906,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1140595187068501420,AlphaNonzeroCrossRowTableJoint6412.r2.form),(7414780530520,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090279966840768,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387629048706432,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396465442487552,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099116360621888,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r24.form),(506198232721243776,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r29.form),(126549558180310944,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active59 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b0w b0wq 33174507401570984462802 x hx h (by decide)
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,126549546135051348),(10,1012396369080410784),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(20,126549546135051348),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active60 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,126549546135051348),(10,1012396369080410784),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(20,126549546135051348),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r20.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active61 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(8,126549546135051348),(9,126549546135051348),(10,506198184540205392),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(23,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active62 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(8,126549546135051348),(9,126549546135051348),(10,506198184540205392),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(23,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r23.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active63 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,253099092270102696),(10,759297276810308088),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(24,126549546135051348),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r9.form),(759297276810308088,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active64 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,253099092270102696),(10,759297276810308088),(11,1012396369080410784),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(19,506198184540205392),(24,126549546135051348),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r9.form),(759297276810308088,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r19.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r24.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active65 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b0w b0wq 33292359109998823174002 x hx h (by decide)
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,126549546135051348),(10,253099092270102696),(11,1012396369080410784),(12,253099092270102696),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(20,126549546135051348),(25,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r20.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b0w b0wq 33292106010906553071306 x hx h (by decide)
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,126549546135051348),(10,253099092270102696),(11,1012396369080410784),(12,253099092270102696),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(20,126549546135051348),(25,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r10.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r20.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b0w b0wq 33292106010906553071306 x hx h (by decide)
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b0w : Weights := [(0,23983852826108335938),(1,1614043802247133138),(2,3060958065234365700),(3,105902215761680),(5,-16451440997556675240),(6,20754125566148421072),(8,632747730675256740),(9,126549546135051348),(11,6074378214482464704),(12,1518594553620616176),(13,-506198184540205392),(14,2530990922701026960),(15,632747730675256740),(16,506198184540205392),(17,1265495461350513480),(21,506198184540205392),(23,2530990922701026960),(25,2530990922701026960),(30,65),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(23983852826108335938,AlphaNonzeroCrossRowTableJoint6412.r0.form),(1614043802247133138,AlphaNonzeroCrossRowTableJoint6412.r1.form),(3060958065234365700,AlphaNonzeroCrossRowTableJoint6412.r2.form),(105902215761680,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-16451440997556675240,AlphaNonzeroCrossRowTableJoint6412.r5.form),(20754125566148421072,AlphaNonzeroCrossRowTableJoint6412.r6.form),(632747730675256740,AlphaNonzeroCrossRowTableJoint6412.r8.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r9.form),(6074378214482464704,AlphaNonzeroCrossRowTableJoint6412.r11.form),(1518594553620616176,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r13.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r14.form),(632747730675256740,AlphaNonzeroCrossRowTableJoint6412.r15.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r16.form),(1265495461350513480,AlphaNonzeroCrossRowTableJoint6412.r17.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r21.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r23.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active68 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b0w b0wq 3711838866039655460622 x hx h (by decide)
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b0w : Weights := [(0,23983852826108335938),(1,1614043802247133138),(2,3060958065234365700),(3,105902215761680),(5,-16451440997556675240),(6,20754125566148421072),(8,632747730675256740),(9,632747730675256740),(11,6074378214482464704),(12,1265495461350513480),(13,-506198184540205392),(14,2530990922701026960),(15,632747730675256740),(16,506198184540205392),(17,1265495461350513480),(22,253099092270102696),(23,2530990922701026960),(25,2530990922701026960),(30,65),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(23983852826108335938,AlphaNonzeroCrossRowTableJoint6412.r0.form),(1614043802247133138,AlphaNonzeroCrossRowTableJoint6412.r1.form),(3060958065234365700,AlphaNonzeroCrossRowTableJoint6412.r2.form),(105902215761680,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-16451440997556675240,AlphaNonzeroCrossRowTableJoint6412.r5.form),(20754125566148421072,AlphaNonzeroCrossRowTableJoint6412.r6.form),(632747730675256740,AlphaNonzeroCrossRowTableJoint6412.r8.form),(632747730675256740,AlphaNonzeroCrossRowTableJoint6412.r9.form),(6074378214482464704,AlphaNonzeroCrossRowTableJoint6412.r11.form),(1265495461350513480,AlphaNonzeroCrossRowTableJoint6412.r12.form),(-506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r13.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r14.form),(632747730675256740,AlphaNonzeroCrossRowTableJoint6412.r15.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r16.form),(1265495461350513480,AlphaNonzeroCrossRowTableJoint6412.r17.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r22.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r23.form),(2530990922701026960,AlphaNonzeroCrossRowTableJoint6412.r25.form),(65,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active69 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b0w b0wq 3711838866039655460622 x hx h (by decide)
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,253099092270102696),(11,1012396369080410784),(12,253099092270102696),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(24,126549546135051348),(25,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r24.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active70 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b0w b0wq 33292106010906553071306 x hx h (by decide)
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,1141021438166068524),(3,17921913436592),(5,-2784090014971129656),(6,3543387291781437744),(9,253099092270102696),(11,1012396369080410784),(12,253099092270102696),(14,506198184540205392),(15,126549546135051348),(17,253099092270102696),(24,126549546135051348),(25,506198184540205392),(30,11),(31,126549546135051348)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,AlphaNonzeroCrossRowTableJoint6412.r0.form),(241995216716271430,AlphaNonzeroCrossRowTableJoint6412.r1.form),(1141021438166068524,AlphaNonzeroCrossRowTableJoint6412.r2.form),(17921913436592,AlphaNonzeroCrossRowTableJoint6412.r3.form),(-2784090014971129656,AlphaNonzeroCrossRowTableJoint6412.r5.form),(3543387291781437744,AlphaNonzeroCrossRowTableJoint6412.r6.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r9.form),(1012396369080410784,AlphaNonzeroCrossRowTableJoint6412.r11.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r12.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r14.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r15.form),(253099092270102696,AlphaNonzeroCrossRowTableJoint6412.r17.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r24.form),(506198184540205392,AlphaNonzeroCrossRowTableJoint6412.r25.form),(11,AlphaNonzeroCrossRowTableJoint6412.r30.form),(126549546135051348,AlphaNonzeroCrossRowTableJoint6412.r31.form)]
private theorem b0w_scan : scanOk active71 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b0w b0wq 33292106010906553071306 x hx h (by decide)
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case71
end alphaNonzeroCrossJoint6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaNonzeroCross

-- merged module BetaKernelAlphaNonzeroCrossRows
section Merged_BetaKernelAlphaNonzeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412
open AlphaNonzeroCrossRowTableJoint6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((x 8) / (2 : ℚ)) - ((3 : ℚ) * (x 3))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((124404419 : ℚ) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((129647294 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(698165851770936313454724 : ℚ)) + ((126549558239940942 : ℚ) * (x 2)) + ((344137850645823496 : ℚ) * (x 4)) + ((172062380156618848 : ℚ) * (x 5)) + ((-(132226848912370408 : ℚ)) * (x 6)) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(698160439783144723142382 : ℚ)) + ((126549546194681346 : ℚ) * (x 2)) + ((344138295487208242 : ℚ) * (x 4)) + ((172062841376425386 : ℚ) * (x 5)) + ((-(132207456342103400 : ℚ)) * (x 6)) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1396331702883928609971498 : ℚ)) + ((253099116360621888 : ℚ) * (x 2)) + ((688275700967334462 : ℚ) * (x 4)) + ((344124760151087758 : ℚ) * (x 5)) + ((-(264453697700131708 : ℚ)) * (x 6)) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1396320878908345429346814 : ℚ)) + ((253099092270102696 : ℚ) * (x 2)) + ((688276590650103954 : ℚ) * (x 4)) + ((344125682590700834 : ℚ) * (x 5)) + ((-(264414912559597692 : ℚ)) * (x 6)) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 19)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31 := by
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
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact e31
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact e31
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact e31
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact e31
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate18 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact e31
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact e31
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
  · exact e31
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
  · exact e31
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case48.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active48,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case49.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active49,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case50.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active50,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case51.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active51,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case52.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active52,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case53.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active53,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case54.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active54,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case55.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active55,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case56.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active56,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case57.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active57,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case58.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active58,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case59.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active59,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
  · exact e31
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case60.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active60,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case61.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active61,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case62.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active62,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case63.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active63,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case64.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active64,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate19 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case65.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active65,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case66.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active66,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate21 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate20 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case67.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active67,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case68.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active68,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate23 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case69.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active69,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate21 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case70.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active70,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i) (e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaNonzeroCrossJoint6412.case71.infeasible x hx
  intro i active
  simp [BetaKernel.alphaNonzeroCrossJoint6412.active71,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
  · exact e31
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.alphaNonzeroCrossJoint6412.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.alphaNonzeroCrossJoint6412.Holds x i.val by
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
  have e31 : BetaKernel.alphaNonzeroCrossJoint6412.Holds x 31 := predicate31 x hx source.row31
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412

end Merged_BetaKernelAlphaNonzeroCrossRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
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
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412
