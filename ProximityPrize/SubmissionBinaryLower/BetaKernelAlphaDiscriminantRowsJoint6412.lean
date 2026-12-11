import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaDiscriminant
section Merged_BetaKernelAlphaDiscriminant
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaDiscriminantRowTableJoint6412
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
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 4 z z) z)) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .le⟩
def r17 : Row := ⟨(n 524288 (n 0 (n (-3) z z) z) (n 0 z (n 0 (n (-1) z z) (n (-1) z z)))), .le⟩
def r18 : Row := ⟨(n 5242880 (n 0 (n (-23) (n 0 (n (-1) z z) z) (n (-5) (n (-2) z z) z)) (n 0 (n 0 (n (-4) z z) z) (n 5 z z))) (n 0 z (n 20 (n (-5) z z) z))), .le⟩
def r19 : Row := ⟨(n 124404419 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n 0 (n (-472) z z) (n 6360 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 129647294 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n (-1) (n (-472) z z) (n 6360 z z))), .lt⟩
def r27 : Row := ⟨(n (-698165851770936313454724) (n 0 (n 0 (n 337035478660 z z) z) (n 172062380156618848 z z)) (n 126549558239940942 (n 344137850645823496 z z) (n (-132226848912370408) z z))), .le⟩
def r28 : Row := ⟨(n (-698160439783144723142382) (n 0 (n 0 (n 814632428936 z z) z) (n 172062841376425386 z z)) (n 126549546194681346 (n 344138295487208242 z z) (n (-132207456342103400) z z))), .le⟩
def r29 : Row := ⟨(n (-1396331702883928609971498) (n 0 (n 0 (n 674070957320 z z) z) (n 344124760151087758 z z)) (n 253099116360621888 (n 688275700967334462 z z) (n (-264453697700131708) z z))), .le⟩
def r30 : Row := ⟨(n (-1396320878908345429346814) (n 0 (n 0 (n 1629264857872 z z) z) (n 344125682590700834 z z)) (n 253099092270102696 (n 688276590650103954 z z) (n (-264414912559597692) z z))), .le⟩
end AlphaDiscriminantRowTableJoint6412
namespace alphaDiscriminantJoint6412
open AlphaDiscriminantRowTableJoint6412
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,22].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,23].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,22,24].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,23,24].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,21,22,25].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,21,23,25].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,22,24,25].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,23,24,25].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,21,22,26].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [20,21,23,26].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,22,24,26].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [20,23,24,26].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [21,22,25,26].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [21,23,25,26].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [22,24,25,26].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [23,24,25,26].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [20,21,22,27].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [20,21,23,27].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [20,22,24,27].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [20,23,24,27].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [21,22,25,27].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [21,23,25,27].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [22,24,25,27].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [23,24,25,27].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,22,28].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,21,23,28].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,22,24,28].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [20,23,24,28].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [21,22,25,28].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [21,23,25,28].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [22,24,25,28].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [23,24,25,28].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,21,22,29].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [20,21,23,29].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [20,22,24,29].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [20,23,24,29].contains i
def active36 (i : ℕ) : Bool := (i < 19) || [21,22,25,29].contains i
def active37 (i : ℕ) : Bool := (i < 19) || [21,23,25,29].contains i
def active38 (i : ℕ) : Bool := (i < 19) || [22,24,25,29].contains i
def active39 (i : ℕ) : Bool := (i < 19) || [23,24,25,29].contains i
def active40 (i : ℕ) : Bool := (i < 19) || [20,21,22,30].contains i
def active41 (i : ℕ) : Bool := (i < 19) || [20,21,23,30].contains i
def active42 (i : ℕ) : Bool := (i < 19) || [20,22,24,30].contains i
def active43 (i : ℕ) : Bool := (i < 19) || [20,23,24,30].contains i
def active44 (i : ℕ) : Bool := (i < 19) || [21,22,25,30].contains i
def active45 (i : ℕ) : Bool := (i < 19) || [21,23,25,30].contains i
def active46 (i : ℕ) : Bool := (i < 19) || [22,24,25,30].contains i
def active47 (i : ℕ) : Bool := (i < 19) || [23,24,25,30].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(9,944),(10,2360),(11,2360),(14,944),(15,236),(16,236),(18,472),(19,15),(20,2360)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(944,AlphaDiscriminantRowTableJoint6412.r9.form),(2360,AlphaDiscriminantRowTableJoint6412.r10.form),(2360,AlphaDiscriminantRowTableJoint6412.r11.form),(944,AlphaDiscriminantRowTableJoint6412.r14.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(2360,AlphaDiscriminantRowTableJoint6412.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 115668209 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(9,944),(10,2360),(11,2360),(14,944),(15,236),(16,236),(18,472),(19,15),(20,2360)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(944,AlphaDiscriminantRowTableJoint6412.r9.form),(2360,AlphaDiscriminantRowTableJoint6412.r10.form),(2360,AlphaDiscriminantRowTableJoint6412.r11.form),(944,AlphaDiscriminantRowTableJoint6412.r14.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(2360,AlphaDiscriminantRowTableJoint6412.r20.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 115668209 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(10,2596),(11,2360),(12,236),(13,-944),(15,236),(16,236),(18,472),(19,15),(20,1888),(22,944),(24,472)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(2596,AlphaDiscriminantRowTableJoint6412.r10.form),(2360,AlphaDiscriminantRowTableJoint6412.r11.form),(236,AlphaDiscriminantRowTableJoint6412.r12.form),(-944,AlphaDiscriminantRowTableJoint6412.r13.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(1888,AlphaDiscriminantRowTableJoint6412.r20.form),(944,AlphaDiscriminantRowTableJoint6412.r22.form),(472,AlphaDiscriminantRowTableJoint6412.r24.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 115667973 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(9,944),(10,2360),(11,2360),(14,944),(15,236),(16,236),(18,472),(19,15),(20,2360)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(944,AlphaDiscriminantRowTableJoint6412.r9.form),(2360,AlphaDiscriminantRowTableJoint6412.r10.form),(2360,AlphaDiscriminantRowTableJoint6412.r11.form),(944,AlphaDiscriminantRowTableJoint6412.r14.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(2360,AlphaDiscriminantRowTableJoint6412.r20.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 115668209 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(9,944),(11,2950),(12,590),(14,944),(15,236),(16,236),(18,472),(19,15),(21,590),(25,1770)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(944,AlphaDiscriminantRowTableJoint6412.r9.form),(2950,AlphaDiscriminantRowTableJoint6412.r11.form),(590,AlphaDiscriminantRowTableJoint6412.r12.form),(944,AlphaDiscriminantRowTableJoint6412.r14.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(590,AlphaDiscriminantRowTableJoint6412.r21.form),(1770,AlphaDiscriminantRowTableJoint6412.r25.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 115667029 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,126080),(4,7080),(6,-7080),(7,8968),(8,944),(9,944),(11,2950),(12,590),(14,944),(15,236),(16,236),(18,472),(19,15),(21,590),(25,1770)]
private def b0wq : List (ℤ × Form) := [(126080,AlphaDiscriminantRowTableJoint6412.r2.form),(7080,AlphaDiscriminantRowTableJoint6412.r4.form),(-7080,AlphaDiscriminantRowTableJoint6412.r6.form),(8968,AlphaDiscriminantRowTableJoint6412.r7.form),(944,AlphaDiscriminantRowTableJoint6412.r8.form),(944,AlphaDiscriminantRowTableJoint6412.r9.form),(2950,AlphaDiscriminantRowTableJoint6412.r11.form),(590,AlphaDiscriminantRowTableJoint6412.r12.form),(944,AlphaDiscriminantRowTableJoint6412.r14.form),(236,AlphaDiscriminantRowTableJoint6412.r15.form),(236,AlphaDiscriminantRowTableJoint6412.r16.form),(472,AlphaDiscriminantRowTableJoint6412.r18.form),(15,AlphaDiscriminantRowTableJoint6412.r19.form),(590,AlphaDiscriminantRowTableJoint6412.r21.form),(1770,AlphaDiscriminantRowTableJoint6412.r25.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 115667029 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,393792),(4,22184),(6,-22184),(7,28792),(8,2360),(11,8024),(12,3776),(13,-2832),(15,708),(16,708),(17,944),(18,1416),(19,47),(22,2832),(24,1180),(25,5900)]
private def b0wq : List (ℤ × Form) := [(393792,AlphaDiscriminantRowTableJoint6412.r2.form),(22184,AlphaDiscriminantRowTableJoint6412.r4.form),(-22184,AlphaDiscriminantRowTableJoint6412.r6.form),(28792,AlphaDiscriminantRowTableJoint6412.r7.form),(2360,AlphaDiscriminantRowTableJoint6412.r8.form),(8024,AlphaDiscriminantRowTableJoint6412.r11.form),(3776,AlphaDiscriminantRowTableJoint6412.r12.form),(-2832,AlphaDiscriminantRowTableJoint6412.r13.form),(708,AlphaDiscriminantRowTableJoint6412.r15.form),(708,AlphaDiscriminantRowTableJoint6412.r16.form),(944,AlphaDiscriminantRowTableJoint6412.r17.form),(1416,AlphaDiscriminantRowTableJoint6412.r18.form),(47,AlphaDiscriminantRowTableJoint6412.r19.form),(2832,AlphaDiscriminantRowTableJoint6412.r22.form),(1180,AlphaDiscriminantRowTableJoint6412.r24.form),(5900,AlphaDiscriminantRowTableJoint6412.r25.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 227392449 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,393792),(4,22184),(6,-22184),(7,28792),(8,2360),(9,2832),(11,8024),(12,2360),(13,-2832),(15,708),(16,708),(17,944),(18,1416),(19,47),(23,1416),(24,1180),(25,5900)]
private def b0wq : List (ℤ × Form) := [(393792,AlphaDiscriminantRowTableJoint6412.r2.form),(22184,AlphaDiscriminantRowTableJoint6412.r4.form),(-22184,AlphaDiscriminantRowTableJoint6412.r6.form),(28792,AlphaDiscriminantRowTableJoint6412.r7.form),(2360,AlphaDiscriminantRowTableJoint6412.r8.form),(2832,AlphaDiscriminantRowTableJoint6412.r9.form),(8024,AlphaDiscriminantRowTableJoint6412.r11.form),(2360,AlphaDiscriminantRowTableJoint6412.r12.form),(-2832,AlphaDiscriminantRowTableJoint6412.r13.form),(708,AlphaDiscriminantRowTableJoint6412.r15.form),(708,AlphaDiscriminantRowTableJoint6412.r16.form),(944,AlphaDiscriminantRowTableJoint6412.r17.form),(1416,AlphaDiscriminantRowTableJoint6412.r18.form),(47,AlphaDiscriminantRowTableJoint6412.r19.form),(1416,AlphaDiscriminantRowTableJoint6412.r23.form),(1180,AlphaDiscriminantRowTableJoint6412.r24.form),(5900,AlphaDiscriminantRowTableJoint6412.r25.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 227392449 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,25208),(4,1416),(5,3),(6,-1416),(7,1789),(8,188),(9,188),(10,470),(11,470),(14,188),(15,47),(16,47),(18,94),(20,470),(26,3)]
private def b0wq : List (ℤ × Form) := [(25208,AlphaDiscriminantRowTableJoint6412.r2.form),(1416,AlphaDiscriminantRowTableJoint6412.r4.form),(3,AlphaDiscriminantRowTableJoint6412.r5.form),(-1416,AlphaDiscriminantRowTableJoint6412.r6.form),(1789,AlphaDiscriminantRowTableJoint6412.r7.form),(188,AlphaDiscriminantRowTableJoint6412.r8.form),(188,AlphaDiscriminantRowTableJoint6412.r9.form),(470,AlphaDiscriminantRowTableJoint6412.r10.form),(470,AlphaDiscriminantRowTableJoint6412.r11.form),(188,AlphaDiscriminantRowTableJoint6412.r14.form),(47,AlphaDiscriminantRowTableJoint6412.r15.form),(47,AlphaDiscriminantRowTableJoint6412.r16.form),(94,AlphaDiscriminantRowTableJoint6412.r18.form),(470,AlphaDiscriminantRowTableJoint6412.r20.form),(3,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 23029988 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,25208),(4,1416),(5,3),(6,-1416),(7,1789),(8,188),(9,188),(10,470),(11,470),(14,188),(15,47),(16,47),(18,94),(20,470),(26,3)]
private def b0wq : List (ℤ × Form) := [(25208,AlphaDiscriminantRowTableJoint6412.r2.form),(1416,AlphaDiscriminantRowTableJoint6412.r4.form),(3,AlphaDiscriminantRowTableJoint6412.r5.form),(-1416,AlphaDiscriminantRowTableJoint6412.r6.form),(1789,AlphaDiscriminantRowTableJoint6412.r7.form),(188,AlphaDiscriminantRowTableJoint6412.r8.form),(188,AlphaDiscriminantRowTableJoint6412.r9.form),(470,AlphaDiscriminantRowTableJoint6412.r10.form),(470,AlphaDiscriminantRowTableJoint6412.r11.form),(188,AlphaDiscriminantRowTableJoint6412.r14.form),(47,AlphaDiscriminantRowTableJoint6412.r15.form),(47,AlphaDiscriminantRowTableJoint6412.r16.form),(94,AlphaDiscriminantRowTableJoint6412.r18.form),(470,AlphaDiscriminantRowTableJoint6412.r20.form),(3,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 23029988 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,25208),(4,1416),(5,3),(6,-1416),(7,1789),(8,188),(10,517),(11,470),(12,47),(13,-188),(15,47),(16,47),(18,94),(20,376),(22,188),(24,94),(26,3)]
private def b0wq : List (ℤ × Form) := [(25208,AlphaDiscriminantRowTableJoint6412.r2.form),(1416,AlphaDiscriminantRowTableJoint6412.r4.form),(3,AlphaDiscriminantRowTableJoint6412.r5.form),(-1416,AlphaDiscriminantRowTableJoint6412.r6.form),(1789,AlphaDiscriminantRowTableJoint6412.r7.form),(188,AlphaDiscriminantRowTableJoint6412.r8.form),(517,AlphaDiscriminantRowTableJoint6412.r10.form),(470,AlphaDiscriminantRowTableJoint6412.r11.form),(47,AlphaDiscriminantRowTableJoint6412.r12.form),(-188,AlphaDiscriminantRowTableJoint6412.r13.form),(47,AlphaDiscriminantRowTableJoint6412.r15.form),(47,AlphaDiscriminantRowTableJoint6412.r16.form),(94,AlphaDiscriminantRowTableJoint6412.r18.form),(376,AlphaDiscriminantRowTableJoint6412.r20.form),(188,AlphaDiscriminantRowTableJoint6412.r22.form),(94,AlphaDiscriminantRowTableJoint6412.r24.form),(3,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 23029941 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,25208),(4,1416),(5,3),(6,-1416),(7,1789),(8,188),(9,188),(10,470),(11,470),(14,188),(15,47),(16,47),(18,94),(20,470),(26,3)]
private def b0wq : List (ℤ × Form) := [(25208,AlphaDiscriminantRowTableJoint6412.r2.form),(1416,AlphaDiscriminantRowTableJoint6412.r4.form),(3,AlphaDiscriminantRowTableJoint6412.r5.form),(-1416,AlphaDiscriminantRowTableJoint6412.r6.form),(1789,AlphaDiscriminantRowTableJoint6412.r7.form),(188,AlphaDiscriminantRowTableJoint6412.r8.form),(188,AlphaDiscriminantRowTableJoint6412.r9.form),(470,AlphaDiscriminantRowTableJoint6412.r10.form),(470,AlphaDiscriminantRowTableJoint6412.r11.form),(188,AlphaDiscriminantRowTableJoint6412.r14.form),(47,AlphaDiscriminantRowTableJoint6412.r15.form),(47,AlphaDiscriminantRowTableJoint6412.r16.form),(94,AlphaDiscriminantRowTableJoint6412.r18.form),(470,AlphaDiscriminantRowTableJoint6412.r20.form),(3,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 23029988 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,50416),(4,2832),(5,6),(6,-2832),(7,3578),(8,376),(9,376),(11,1175),(12,235),(14,376),(15,94),(16,94),(18,188),(21,235),(25,705),(26,6)]
private def b0wq : List (ℤ × Form) := [(50416,AlphaDiscriminantRowTableJoint6412.r2.form),(2832,AlphaDiscriminantRowTableJoint6412.r4.form),(6,AlphaDiscriminantRowTableJoint6412.r5.form),(-2832,AlphaDiscriminantRowTableJoint6412.r6.form),(3578,AlphaDiscriminantRowTableJoint6412.r7.form),(376,AlphaDiscriminantRowTableJoint6412.r8.form),(376,AlphaDiscriminantRowTableJoint6412.r9.form),(1175,AlphaDiscriminantRowTableJoint6412.r11.form),(235,AlphaDiscriminantRowTableJoint6412.r12.form),(376,AlphaDiscriminantRowTableJoint6412.r14.form),(94,AlphaDiscriminantRowTableJoint6412.r15.form),(94,AlphaDiscriminantRowTableJoint6412.r16.form),(188,AlphaDiscriminantRowTableJoint6412.r18.form),(235,AlphaDiscriminantRowTableJoint6412.r21.form),(705,AlphaDiscriminantRowTableJoint6412.r25.form),(6,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 46059506 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,50416),(4,2832),(5,6),(6,-2832),(7,3578),(8,376),(9,376),(11,1175),(12,235),(14,376),(15,94),(16,94),(18,188),(21,235),(25,705),(26,6)]
private def b0wq : List (ℤ × Form) := [(50416,AlphaDiscriminantRowTableJoint6412.r2.form),(2832,AlphaDiscriminantRowTableJoint6412.r4.form),(6,AlphaDiscriminantRowTableJoint6412.r5.form),(-2832,AlphaDiscriminantRowTableJoint6412.r6.form),(3578,AlphaDiscriminantRowTableJoint6412.r7.form),(376,AlphaDiscriminantRowTableJoint6412.r8.form),(376,AlphaDiscriminantRowTableJoint6412.r9.form),(1175,AlphaDiscriminantRowTableJoint6412.r11.form),(235,AlphaDiscriminantRowTableJoint6412.r12.form),(376,AlphaDiscriminantRowTableJoint6412.r14.form),(94,AlphaDiscriminantRowTableJoint6412.r15.form),(94,AlphaDiscriminantRowTableJoint6412.r16.form),(188,AlphaDiscriminantRowTableJoint6412.r18.form),(235,AlphaDiscriminantRowTableJoint6412.r21.form),(705,AlphaDiscriminantRowTableJoint6412.r25.form),(6,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 46059506 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,8376),(4,472),(5,1),(6,-472),(7,611),(8,50),(11,170),(12,80),(13,-60),(15,15),(16,15),(17,20),(18,30),(22,60),(24,25),(25,125),(26,1)]
private def b0wq : List (ℤ × Form) := [(8376,AlphaDiscriminantRowTableJoint6412.r2.form),(472,AlphaDiscriminantRowTableJoint6412.r4.form),(1,AlphaDiscriminantRowTableJoint6412.r5.form),(-472,AlphaDiscriminantRowTableJoint6412.r6.form),(611,AlphaDiscriminantRowTableJoint6412.r7.form),(50,AlphaDiscriminantRowTableJoint6412.r8.form),(170,AlphaDiscriminantRowTableJoint6412.r11.form),(80,AlphaDiscriminantRowTableJoint6412.r12.form),(-60,AlphaDiscriminantRowTableJoint6412.r13.form),(15,AlphaDiscriminantRowTableJoint6412.r15.form),(15,AlphaDiscriminantRowTableJoint6412.r16.form),(20,AlphaDiscriminantRowTableJoint6412.r17.form),(30,AlphaDiscriminantRowTableJoint6412.r18.form),(60,AlphaDiscriminantRowTableJoint6412.r22.form),(25,AlphaDiscriminantRowTableJoint6412.r24.form),(125,AlphaDiscriminantRowTableJoint6412.r25.form),(1,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 4815760 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,8376),(4,472),(5,1),(6,-472),(7,611),(8,50),(9,60),(11,170),(12,50),(13,-60),(15,15),(16,15),(17,20),(18,30),(23,30),(24,25),(25,125),(26,1)]
private def b0wq : List (ℤ × Form) := [(8376,AlphaDiscriminantRowTableJoint6412.r2.form),(472,AlphaDiscriminantRowTableJoint6412.r4.form),(1,AlphaDiscriminantRowTableJoint6412.r5.form),(-472,AlphaDiscriminantRowTableJoint6412.r6.form),(611,AlphaDiscriminantRowTableJoint6412.r7.form),(50,AlphaDiscriminantRowTableJoint6412.r8.form),(60,AlphaDiscriminantRowTableJoint6412.r9.form),(170,AlphaDiscriminantRowTableJoint6412.r11.form),(50,AlphaDiscriminantRowTableJoint6412.r12.form),(-60,AlphaDiscriminantRowTableJoint6412.r13.form),(15,AlphaDiscriminantRowTableJoint6412.r15.form),(15,AlphaDiscriminantRowTableJoint6412.r16.form),(20,AlphaDiscriminantRowTableJoint6412.r17.form),(30,AlphaDiscriminantRowTableJoint6412.r18.form),(30,AlphaDiscriminantRowTableJoint6412.r23.form),(25,AlphaDiscriminantRowTableJoint6412.r24.form),(125,AlphaDiscriminantRowTableJoint6412.r25.form),(1,AlphaDiscriminantRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 4815760 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,3627979322752004758),(1,358545383457116446),(2,18681035463781088),(3,6403674094540),(5,-2404441606558877898),(6,2910639839518641666),(8,253099116479881884),(9,253099116479881884),(10,632747791199704710),(11,632747791199704710),(14,253099116479881884),(15,63274779119970471),(16,63274779119970471),(18,126549558239940942),(20,632747791199704710),(27,19)]
private def b0wq : List (ℤ × Form) := [(3627979322752004758,AlphaDiscriminantRowTableJoint6412.r0.form),(358545383457116446,AlphaDiscriminantRowTableJoint6412.r1.form),(18681035463781088,AlphaDiscriminantRowTableJoint6412.r2.form),(6403674094540,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441606558877898,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639839518641666,AlphaDiscriminantRowTableJoint6412.r6.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r8.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r9.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r10.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r11.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r14.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r15.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r16.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r18.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 4523865105251367910569 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,3627979322752004758),(1,358545383457116446),(2,18681035463781088),(3,6403674094540),(5,-2404441606558877898),(6,2910639839518641666),(8,253099116479881884),(9,253099116479881884),(10,632747791199704710),(11,632747791199704710),(14,253099116479881884),(15,63274779119970471),(16,63274779119970471),(18,126549558239940942),(20,632747791199704710),(27,19)]
private def b0wq : List (ℤ × Form) := [(3627979322752004758,AlphaDiscriminantRowTableJoint6412.r0.form),(358545383457116446,AlphaDiscriminantRowTableJoint6412.r1.form),(18681035463781088,AlphaDiscriminantRowTableJoint6412.r2.form),(6403674094540,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441606558877898,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639839518641666,AlphaDiscriminantRowTableJoint6412.r6.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r8.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r9.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r10.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r11.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r14.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r15.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r16.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r18.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 4523865105251367910569 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,3627979322752004758),(1,358545383457116446),(2,18681035463781088),(3,6403674094540),(5,-2404441606558877898),(6,2910639839518641666),(8,253099116479881884),(10,696022570319675181),(11,632747791199704710),(12,63274779119970471),(13,-253099116479881884),(15,63274779119970471),(16,63274779119970471),(18,126549558239940942),(20,506198232959763768),(22,253099116479881884),(24,126549558239940942),(27,19)]
private def b0wq : List (ℤ × Form) := [(3627979322752004758,AlphaDiscriminantRowTableJoint6412.r0.form),(358545383457116446,AlphaDiscriminantRowTableJoint6412.r1.form),(18681035463781088,AlphaDiscriminantRowTableJoint6412.r2.form),(6403674094540,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441606558877898,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639839518641666,AlphaDiscriminantRowTableJoint6412.r6.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r8.form),(696022570319675181,AlphaDiscriminantRowTableJoint6412.r10.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r11.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r12.form),(-253099116479881884,AlphaDiscriminantRowTableJoint6412.r13.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r15.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r16.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r18.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r20.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r22.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r24.form),(19,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 4523801830472247940098 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,3627979322752004758),(1,358545383457116446),(2,18681035463781088),(3,6403674094540),(5,-2404441606558877898),(6,2910639839518641666),(8,253099116479881884),(9,253099116479881884),(10,632747791199704710),(11,632747791199704710),(14,253099116479881884),(15,63274779119970471),(16,63274779119970471),(18,126549558239940942),(20,632747791199704710),(27,19)]
private def b0wq : List (ℤ × Form) := [(3627979322752004758,AlphaDiscriminantRowTableJoint6412.r0.form),(358545383457116446,AlphaDiscriminantRowTableJoint6412.r1.form),(18681035463781088,AlphaDiscriminantRowTableJoint6412.r2.form),(6403674094540,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441606558877898,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639839518641666,AlphaDiscriminantRowTableJoint6412.r6.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r8.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r9.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r10.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r11.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r14.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r15.form),(63274779119970471,AlphaDiscriminantRowTableJoint6412.r16.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r18.form),(632747791199704710,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 4523865105251367910569 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,7255958645504009516),(1,717090766914232892),(2,37362070927562176),(3,12807348189080),(5,-4808883213117755796),(6,5821279679037283332),(8,506198232959763768),(9,506198232959763768),(11,1581869477999261775),(12,316373895599852355),(14,506198232959763768),(15,126549558239940942),(16,126549558239940942),(18,253099116479881884),(21,316373895599852355),(25,949121686799557065),(27,38)]
private def b0wq : List (ℤ × Form) := [(7255958645504009516,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766914232892,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070927562176,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883213117755796,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279679037283332,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869477999261775,AlphaDiscriminantRowTableJoint6412.r11.form),(316373895599852355,AlphaDiscriminantRowTableJoint6412.r12.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r18.form),(316373895599852355,AlphaDiscriminantRowTableJoint6412.r21.form),(949121686799557065,AlphaDiscriminantRowTableJoint6412.r25.form),(38,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 9047097462711536116428 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,7255958645504009516),(1,717090766914232892),(2,37362070927562176),(3,12807348189080),(5,-4808883213117755796),(6,5821279679037283332),(8,506198232959763768),(9,506198232959763768),(11,1581869477999261775),(12,316373895599852355),(14,506198232959763768),(15,126549558239940942),(16,126549558239940942),(18,253099116479881884),(21,316373895599852355),(25,949121686799557065),(27,38)]
private def b0wq : List (ℤ × Form) := [(7255958645504009516,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766914232892,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070927562176,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883213117755796,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279679037283332,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869477999261775,AlphaDiscriminantRowTableJoint6412.r11.form),(316373895599852355,AlphaDiscriminantRowTableJoint6412.r12.form),(506198232959763768,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558239940942,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116479881884,AlphaDiscriminantRowTableJoint6412.r18.form),(316373895599852355,AlphaDiscriminantRowTableJoint6412.r21.form),(949121686799557065,AlphaDiscriminantRowTableJoint6412.r25.form),(38,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 9047097462711536116428 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,34503576064198987818),(1,3013764964674537234),(3,472925966750733148),(4,472864289258138368),(5,-23158569157909192386),(6,28473650603986711950),(8,1898243373599114130),(11,6454027470236988042),(12,3037189397758582608),(13,-2277892048318936956),(15,569473012079734239),(16,569473012079734239),(17,759297349439645652),(18,1138946024159468478),(22,2277892048318936956),(24,949121686799557065),(25,4745608433997785325),(27,183)]
private def b0wq : List (ℤ × Form) := [(34503576064198987818,AlphaDiscriminantRowTableJoint6412.r0.form),(3013764964674537234,AlphaDiscriminantRowTableJoint6412.r1.form),(472925966750733148,AlphaDiscriminantRowTableJoint6412.r3.form),(472864289258138368,AlphaDiscriminantRowTableJoint6412.r4.form),(-23158569157909192386,AlphaDiscriminantRowTableJoint6412.r5.form),(28473650603986711950,AlphaDiscriminantRowTableJoint6412.r6.form),(1898243373599114130,AlphaDiscriminantRowTableJoint6412.r8.form),(6454027470236988042,AlphaDiscriminantRowTableJoint6412.r11.form),(3037189397758582608,AlphaDiscriminantRowTableJoint6412.r12.form),(-2277892048318936956,AlphaDiscriminantRowTableJoint6412.r13.form),(569473012079734239,AlphaDiscriminantRowTableJoint6412.r15.form),(569473012079734239,AlphaDiscriminantRowTableJoint6412.r16.form),(759297349439645652,AlphaDiscriminantRowTableJoint6412.r17.form),(1138946024159468478,AlphaDiscriminantRowTableJoint6412.r18.form),(2277892048318936956,AlphaDiscriminantRowTableJoint6412.r22.form),(949121686799557065,AlphaDiscriminantRowTableJoint6412.r24.form),(4745608433997785325,AlphaDiscriminantRowTableJoint6412.r25.form),(183,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 4771797865169719907 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,34503576064198987818),(1,3013764964674537234),(3,472925966750733148),(4,472864289258138368),(5,-23158569157909192386),(6,28473650603986711950),(8,1898243373599114130),(9,2277892048318936956),(11,6454027470236988042),(12,1898243373599114130),(13,-2277892048318936956),(15,569473012079734239),(16,569473012079734239),(17,759297349439645652),(18,1138946024159468478),(23,1138946024159468478),(24,949121686799557065),(25,4745608433997785325),(27,183)]
private def b0wq : List (ℤ × Form) := [(34503576064198987818,AlphaDiscriminantRowTableJoint6412.r0.form),(3013764964674537234,AlphaDiscriminantRowTableJoint6412.r1.form),(472925966750733148,AlphaDiscriminantRowTableJoint6412.r3.form),(472864289258138368,AlphaDiscriminantRowTableJoint6412.r4.form),(-23158569157909192386,AlphaDiscriminantRowTableJoint6412.r5.form),(28473650603986711950,AlphaDiscriminantRowTableJoint6412.r6.form),(1898243373599114130,AlphaDiscriminantRowTableJoint6412.r8.form),(2277892048318936956,AlphaDiscriminantRowTableJoint6412.r9.form),(6454027470236988042,AlphaDiscriminantRowTableJoint6412.r11.form),(1898243373599114130,AlphaDiscriminantRowTableJoint6412.r12.form),(-2277892048318936956,AlphaDiscriminantRowTableJoint6412.r13.form),(569473012079734239,AlphaDiscriminantRowTableJoint6412.r15.form),(569473012079734239,AlphaDiscriminantRowTableJoint6412.r16.form),(759297349439645652,AlphaDiscriminantRowTableJoint6412.r17.form),(1138946024159468478,AlphaDiscriminantRowTableJoint6412.r18.form),(1138946024159468478,AlphaDiscriminantRowTableJoint6412.r23.form),(949121686799557065,AlphaDiscriminantRowTableJoint6412.r24.form),(4745608433997785325,AlphaDiscriminantRowTableJoint6412.r25.form),(183,AlphaDiscriminantRowTableJoint6412.r27.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 4771797865169719907 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,3627988051779285640),(1,358554423674411376),(2,19049253393662320),(3,15478016149784),(5,-2404441377698945574),(6,2910639562477670958),(8,253099092389362692),(9,253099092389362692),(10,632747730973406730),(11,632747730973406730),(14,253099092389362692),(15,63274773097340673),(16,63274773097340673),(18,126549546194681346),(20,632747730973406730),(28,19)]
private def b0wq : List (ℤ × Form) := [(3627988051779285640,AlphaDiscriminantRowTableJoint6412.r0.form),(358554423674411376,AlphaDiscriminantRowTableJoint6412.r1.form),(19049253393662320,AlphaDiscriminantRowTableJoint6412.r2.form),(15478016149784,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441377698945574,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639562477670958,AlphaDiscriminantRowTableJoint6412.r6.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r8.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r9.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r10.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r11.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r14.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r15.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r16.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r18.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 4625429837031799040217 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,3627988051779285640),(1,358554423674411376),(2,19049253393662320),(3,15478016149784),(5,-2404441377698945574),(6,2910639562477670958),(8,253099092389362692),(9,253099092389362692),(10,632747730973406730),(11,632747730973406730),(14,253099092389362692),(15,63274773097340673),(16,63274773097340673),(18,126549546194681346),(20,632747730973406730),(28,19)]
private def b0wq : List (ℤ × Form) := [(3627988051779285640,AlphaDiscriminantRowTableJoint6412.r0.form),(358554423674411376,AlphaDiscriminantRowTableJoint6412.r1.form),(19049253393662320,AlphaDiscriminantRowTableJoint6412.r2.form),(15478016149784,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441377698945574,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639562477670958,AlphaDiscriminantRowTableJoint6412.r6.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r8.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r9.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r10.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r11.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r14.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r15.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r16.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r18.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 4625429837031799040217 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,3627988051779285640),(1,358554423674411376),(2,19049253393662320),(3,15478016149784),(5,-2404441377698945574),(6,2910639562477670958),(8,253099092389362692),(10,696022504070747403),(11,632747730973406730),(12,63274773097340673),(13,-253099092389362692),(15,63274773097340673),(16,63274773097340673),(18,126549546194681346),(20,506198184778725384),(22,253099092389362692),(24,126549546194681346),(28,19)]
private def b0wq : List (ℤ × Form) := [(3627988051779285640,AlphaDiscriminantRowTableJoint6412.r0.form),(358554423674411376,AlphaDiscriminantRowTableJoint6412.r1.form),(19049253393662320,AlphaDiscriminantRowTableJoint6412.r2.form),(15478016149784,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441377698945574,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639562477670958,AlphaDiscriminantRowTableJoint6412.r6.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r8.form),(696022504070747403,AlphaDiscriminantRowTableJoint6412.r10.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r11.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r12.form),(-253099092389362692,AlphaDiscriminantRowTableJoint6412.r13.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r15.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r16.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r18.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r20.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r22.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r24.form),(19,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 4625366562258701699544 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,3627988051779285640),(1,358554423674411376),(2,19049253393662320),(3,15478016149784),(5,-2404441377698945574),(6,2910639562477670958),(8,253099092389362692),(9,253099092389362692),(10,632747730973406730),(11,632747730973406730),(14,253099092389362692),(15,63274773097340673),(16,63274773097340673),(18,126549546194681346),(20,632747730973406730),(28,19)]
private def b0wq : List (ℤ × Form) := [(3627988051779285640,AlphaDiscriminantRowTableJoint6412.r0.form),(358554423674411376,AlphaDiscriminantRowTableJoint6412.r1.form),(19049253393662320,AlphaDiscriminantRowTableJoint6412.r2.form),(15478016149784,AlphaDiscriminantRowTableJoint6412.r3.form),(-2404441377698945574,AlphaDiscriminantRowTableJoint6412.r5.form),(2910639562477670958,AlphaDiscriminantRowTableJoint6412.r6.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r8.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r9.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r10.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r11.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r14.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r15.form),(63274773097340673,AlphaDiscriminantRowTableJoint6412.r16.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r18.form),(632747730973406730,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 4625429837031799040217 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,7255976103558571280),(1,717108847348822752),(2,38098506787324640),(3,30956032299568),(5,-4808882755397891148),(6,5821279124955341916),(8,506198184778725384),(9,506198184778725384),(11,1581869327433516825),(12,316373865486703365),(14,506198184778725384),(15,126549546194681346),(16,126549546194681346),(18,253099092389362692),(21,316373865486703365),(25,949121596460110095),(28,38)]
private def b0wq : List (ℤ × Form) := [(7255976103558571280,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847348822752,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506787324640,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882755397891148,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279124955341916,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869327433516825,AlphaDiscriminantRowTableJoint6412.r11.form),(316373865486703365,AlphaDiscriminantRowTableJoint6412.r12.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r18.form),(316373865486703365,AlphaDiscriminantRowTableJoint6412.r21.form),(949121596460110095,AlphaDiscriminantRowTableJoint6412.r25.form),(38,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 9250226926332624673704 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,7255976103558571280),(1,717108847348822752),(2,38098506787324640),(3,30956032299568),(5,-4808882755397891148),(6,5821279124955341916),(8,506198184778725384),(9,506198184778725384),(11,1581869327433516825),(12,316373865486703365),(14,506198184778725384),(15,126549546194681346),(16,126549546194681346),(18,253099092389362692),(21,316373865486703365),(25,949121596460110095),(28,38)]
private def b0wq : List (ℤ × Form) := [(7255976103558571280,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847348822752,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506787324640,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882755397891148,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279124955341916,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869327433516825,AlphaDiscriminantRowTableJoint6412.r11.form),(316373865486703365,AlphaDiscriminantRowTableJoint6412.r12.form),(506198184778725384,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546194681346,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092389362692,AlphaDiscriminantRowTableJoint6412.r18.form),(316373865486703365,AlphaDiscriminantRowTableJoint6412.r21.form),(949121596460110095,AlphaDiscriminantRowTableJoint6412.r25.form),(38,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 9250226926332624673704 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,34503660180355805436),(1,3013852078082542788),(3,471831142921921928),(4,471682065187426640),(5,-23158566953626686318),(6,28473647893803302850),(8,1898243192920220190),(11,6454026855928748646),(12,3037189108672352304),(13,-2277891831504264228),(15,569472957876066057),(16,569472957876066057),(17,759297277168088076),(18,1138945915752132114),(22,2277891831504264228),(24,949121596460110095),(25,4745607982300550475),(28,183)]
private def b0wq : List (ℤ × Form) := [(34503660180355805436,AlphaDiscriminantRowTableJoint6412.r0.form),(3013852078082542788,AlphaDiscriminantRowTableJoint6412.r1.form),(471831142921921928,AlphaDiscriminantRowTableJoint6412.r3.form),(471682065187426640,AlphaDiscriminantRowTableJoint6412.r4.form),(-23158566953626686318,AlphaDiscriminantRowTableJoint6412.r5.form),(28473647893803302850,AlphaDiscriminantRowTableJoint6412.r6.form),(1898243192920220190,AlphaDiscriminantRowTableJoint6412.r8.form),(6454026855928748646,AlphaDiscriminantRowTableJoint6412.r11.form),(3037189108672352304,AlphaDiscriminantRowTableJoint6412.r12.form),(-2277891831504264228,AlphaDiscriminantRowTableJoint6412.r13.form),(569472957876066057,AlphaDiscriminantRowTableJoint6412.r15.form),(569472957876066057,AlphaDiscriminantRowTableJoint6412.r16.form),(759297277168088076,AlphaDiscriminantRowTableJoint6412.r17.form),(1138945915752132114,AlphaDiscriminantRowTableJoint6412.r18.form),(2277891831504264228,AlphaDiscriminantRowTableJoint6412.r22.form),(949121596460110095,AlphaDiscriminantRowTableJoint6412.r24.form),(4745607982300550475,AlphaDiscriminantRowTableJoint6412.r25.form),(183,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 1039537662042272452855 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,34503660180355805436),(1,3013852078082542788),(3,471831142921921928),(4,471682065187426640),(5,-23158566953626686318),(6,28473647893803302850),(8,1898243192920220190),(9,2277891831504264228),(11,6454026855928748646),(12,1898243192920220190),(13,-2277891831504264228),(15,569472957876066057),(16,569472957876066057),(17,759297277168088076),(18,1138945915752132114),(23,1138945915752132114),(24,949121596460110095),(25,4745607982300550475),(28,183)]
private def b0wq : List (ℤ × Form) := [(34503660180355805436,AlphaDiscriminantRowTableJoint6412.r0.form),(3013852078082542788,AlphaDiscriminantRowTableJoint6412.r1.form),(471831142921921928,AlphaDiscriminantRowTableJoint6412.r3.form),(471682065187426640,AlphaDiscriminantRowTableJoint6412.r4.form),(-23158566953626686318,AlphaDiscriminantRowTableJoint6412.r5.form),(28473647893803302850,AlphaDiscriminantRowTableJoint6412.r6.form),(1898243192920220190,AlphaDiscriminantRowTableJoint6412.r8.form),(2277891831504264228,AlphaDiscriminantRowTableJoint6412.r9.form),(6454026855928748646,AlphaDiscriminantRowTableJoint6412.r11.form),(1898243192920220190,AlphaDiscriminantRowTableJoint6412.r12.form),(-2277891831504264228,AlphaDiscriminantRowTableJoint6412.r13.form),(569472957876066057,AlphaDiscriminantRowTableJoint6412.r15.form),(569472957876066057,AlphaDiscriminantRowTableJoint6412.r16.form),(759297277168088076,AlphaDiscriminantRowTableJoint6412.r17.form),(1138945915752132114,AlphaDiscriminantRowTableJoint6412.r18.form),(1138945915752132114,AlphaDiscriminantRowTableJoint6412.r23.form),(949121596460110095,AlphaDiscriminantRowTableJoint6412.r24.form),(4745607982300550475,AlphaDiscriminantRowTableJoint6412.r25.form),(183,AlphaDiscriminantRowTableJoint6412.r28.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 1039537662042272452855 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(9,506198232721243776),(10,1265495581803109440),(11,1265495581803109440),(14,506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(20,1265495581803109440),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r11.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 9047730206129554822338 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(9,506198232721243776),(10,1265495581803109440),(11,1265495581803109440),(14,506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(20,1265495581803109440),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r11.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 9047730206129554822338 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(10,1392045139983420384),(11,1265495581803109440),(12,126549558180310944),(13,-506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(20,1012396465442487552),(22,506198232721243776),(24,253099116360621888),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(1392045139983420384,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r11.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r12.form),(-506198232721243776,AlphaDiscriminantRowTableJoint6412.r13.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(1012396465442487552,AlphaDiscriminantRowTableJoint6412.r20.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r22.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r24.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 9047603656571374511394 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(9,506198232721243776),(10,1265495581803109440),(11,1265495581803109440),(14,506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(20,1265495581803109440),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r11.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495581803109440,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 9047730206129554822338 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(9,506198232721243776),(11,1581869477253886800),(12,316373895450777360),(14,506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(21,316373895450777360),(25,949121686352332080),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869477253886800,AlphaDiscriminantRowTableJoint6412.r11.form),(316373895450777360,AlphaDiscriminantRowTableJoint6412.r12.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(316373895450777360,AlphaDiscriminantRowTableJoint6412.r21.form),(949121686352332080,AlphaDiscriminantRowTableJoint6412.r25.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 9047097458338653267618 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,7255958642085051354),(1,717090766576363978),(2,37362070909935308),(3,12807348189080),(5,-4808883210851815872),(6,5821279676294303424),(8,506198232721243776),(9,506198232721243776),(11,1581869477253886800),(12,316373895450777360),(14,506198232721243776),(15,126549558180310944),(16,126549558180310944),(18,253099116360621888),(21,316373895450777360),(25,949121686352332080),(29,19)]
private def b0wq : List (ℤ × Form) := [(7255958642085051354,AlphaDiscriminantRowTableJoint6412.r0.form),(717090766576363978,AlphaDiscriminantRowTableJoint6412.r1.form),(37362070909935308,AlphaDiscriminantRowTableJoint6412.r2.form),(12807348189080,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808883210851815872,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279676294303424,AlphaDiscriminantRowTableJoint6412.r6.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r8.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869477253886800,AlphaDiscriminantRowTableJoint6412.r11.form),(316373895450777360,AlphaDiscriminantRowTableJoint6412.r12.form),(506198232721243776,AlphaDiscriminantRowTableJoint6412.r14.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r15.form),(126549558180310944,AlphaDiscriminantRowTableJoint6412.r16.form),(253099116360621888,AlphaDiscriminantRowTableJoint6412.r18.form),(316373895450777360,AlphaDiscriminantRowTableJoint6412.r21.form),(949121686352332080,AlphaDiscriminantRowTableJoint6412.r25.form),(19,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 9047097458338653267618 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,1131264788457086586),(1,98811966008346474),(3,15505769394359188),(4,15503747181487228),(5,-759297349081865664),(6,933562314444916800),(8,62237487629661120),(11,211607457940847808),(12,99579980207457792),(13,-74684985155593344),(15,18671246288898336),(16,18671246288898336),(17,24894995051864448),(18,37342492577796672),(22,74684985155593344),(24,31118743814830560),(25,155593719074152800),(29,3)]
private def b0wq : List (ℤ × Form) := [(1131264788457086586,AlphaDiscriminantRowTableJoint6412.r0.form),(98811966008346474,AlphaDiscriminantRowTableJoint6412.r1.form),(15505769394359188,AlphaDiscriminantRowTableJoint6412.r3.form),(15503747181487228,AlphaDiscriminantRowTableJoint6412.r4.form),(-759297349081865664,AlphaDiscriminantRowTableJoint6412.r5.form),(933562314444916800,AlphaDiscriminantRowTableJoint6412.r6.form),(62237487629661120,AlphaDiscriminantRowTableJoint6412.r8.form),(211607457940847808,AlphaDiscriminantRowTableJoint6412.r11.form),(99579980207457792,AlphaDiscriminantRowTableJoint6412.r12.form),(-74684985155593344,AlphaDiscriminantRowTableJoint6412.r13.form),(18671246288898336,AlphaDiscriminantRowTableJoint6412.r15.form),(18671246288898336,AlphaDiscriminantRowTableJoint6412.r16.form),(24894995051864448,AlphaDiscriminantRowTableJoint6412.r17.form),(37342492577796672,AlphaDiscriminantRowTableJoint6412.r18.form),(74684985155593344,AlphaDiscriminantRowTableJoint6412.r22.form),(31118743814830560,AlphaDiscriminantRowTableJoint6412.r24.form),(155593719074152800,AlphaDiscriminantRowTableJoint6412.r25.form),(3,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 156452371540231766 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,1131264788457086586),(1,98811966008346474),(3,15505769394359188),(4,15503747181487228),(5,-759297349081865664),(6,933562314444916800),(8,62237487629661120),(9,74684985155593344),(11,211607457940847808),(12,62237487629661120),(13,-74684985155593344),(15,18671246288898336),(16,18671246288898336),(17,24894995051864448),(18,37342492577796672),(23,37342492577796672),(24,31118743814830560),(25,155593719074152800),(29,3)]
private def b0wq : List (ℤ × Form) := [(1131264788457086586,AlphaDiscriminantRowTableJoint6412.r0.form),(98811966008346474,AlphaDiscriminantRowTableJoint6412.r1.form),(15505769394359188,AlphaDiscriminantRowTableJoint6412.r3.form),(15503747181487228,AlphaDiscriminantRowTableJoint6412.r4.form),(-759297349081865664,AlphaDiscriminantRowTableJoint6412.r5.form),(933562314444916800,AlphaDiscriminantRowTableJoint6412.r6.form),(62237487629661120,AlphaDiscriminantRowTableJoint6412.r8.form),(74684985155593344,AlphaDiscriminantRowTableJoint6412.r9.form),(211607457940847808,AlphaDiscriminantRowTableJoint6412.r11.form),(62237487629661120,AlphaDiscriminantRowTableJoint6412.r12.form),(-74684985155593344,AlphaDiscriminantRowTableJoint6412.r13.form),(18671246288898336,AlphaDiscriminantRowTableJoint6412.r15.form),(18671246288898336,AlphaDiscriminantRowTableJoint6412.r16.form),(24894995051864448,AlphaDiscriminantRowTableJoint6412.r17.form),(37342492577796672,AlphaDiscriminantRowTableJoint6412.r18.form),(37342492577796672,AlphaDiscriminantRowTableJoint6412.r23.form),(31118743814830560,AlphaDiscriminantRowTableJoint6412.r24.form),(155593719074152800,AlphaDiscriminantRowTableJoint6412.r25.form),(3,AlphaDiscriminantRowTableJoint6412.r29.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 156452371540231766 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(9,506198184540205392),(10,1265495461350513480),(11,1265495461350513480),(14,506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(20,1265495461350513480),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r11.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 9250859669690417081634 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(9,506198184540205392),(10,1265495461350513480),(11,1265495461350513480),(14,506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(20,1265495461350513480),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r11.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 9250859669690417081634 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(10,1392045007485564828),(11,1265495461350513480),(12,126549546135051348),(13,-506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(20,1012396369080410784),(22,506198184540205392),(24,253099092270102696),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(1392045007485564828,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r11.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r12.form),(-506198184540205392,AlphaDiscriminantRowTableJoint6412.r13.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(1012396369080410784,AlphaDiscriminantRowTableJoint6412.r20.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r22.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r24.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 9250733120144282030286 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(9,506198184540205392),(10,1265495461350513480),(11,1265495461350513480),(14,506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(20,1265495461350513480),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r9.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r10.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r11.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r20.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 9250859669690417081634 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(9,506198184540205392),(11,1581869326688141850),(12,316373865337628370),(14,506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(21,316373865337628370),(25,949121596012885110),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869326688141850,AlphaDiscriminantRowTableJoint6412.r11.form),(316373865337628370,AlphaDiscriminantRowTableJoint6412.r12.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(316373865337628370,AlphaDiscriminantRowTableJoint6412.r21.form),(949121596012885110,AlphaDiscriminantRowTableJoint6412.r25.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 9250226921959741824894 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,7255976100139613118),(1,717108847010953838),(2,38098506769697772),(3,30956032299568),(5,-4808882753131951224),(6,5821279122212362008),(8,506198184540205392),(9,506198184540205392),(11,1581869326688141850),(12,316373865337628370),(14,506198184540205392),(15,126549546135051348),(16,126549546135051348),(18,253099092270102696),(21,316373865337628370),(25,949121596012885110),(30,19)]
private def b0wq : List (ℤ × Form) := [(7255976100139613118,AlphaDiscriminantRowTableJoint6412.r0.form),(717108847010953838,AlphaDiscriminantRowTableJoint6412.r1.form),(38098506769697772,AlphaDiscriminantRowTableJoint6412.r2.form),(30956032299568,AlphaDiscriminantRowTableJoint6412.r3.form),(-4808882753131951224,AlphaDiscriminantRowTableJoint6412.r5.form),(5821279122212362008,AlphaDiscriminantRowTableJoint6412.r6.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r8.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r9.form),(1581869326688141850,AlphaDiscriminantRowTableJoint6412.r11.form),(316373865337628370,AlphaDiscriminantRowTableJoint6412.r12.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r14.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r15.form),(126549546135051348,AlphaDiscriminantRowTableJoint6412.r16.form),(253099092270102696,AlphaDiscriminantRowTableJoint6412.r18.form),(316373865337628370,AlphaDiscriminantRowTableJoint6412.r21.form),(949121596012885110,AlphaDiscriminantRowTableJoint6412.r25.form),(19,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 9250226921959741824894 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,23002440109398638994),(1,2009234717775048674),(3,314554095132762676),(4,314454709976432484),(5,-15439044628476264456),(6,18982431920257702200),(8,1265495461350513480),(11,4302684568591745832),(12,2024792738160821568),(13,-1518594553620616176),(15,379648638405154044),(16,379648638405154044),(17,506198184540205392),(18,759297276810308088),(22,1518594553620616176),(24,632747730675256740),(25,3163738653376283700),(30,61)]
private def b0wq : List (ℤ × Form) := [(23002440109398638994,AlphaDiscriminantRowTableJoint6412.r0.form),(2009234717775048674,AlphaDiscriminantRowTableJoint6412.r1.form),(314554095132762676,AlphaDiscriminantRowTableJoint6412.r3.form),(314454709976432484,AlphaDiscriminantRowTableJoint6412.r4.form),(-15439044628476264456,AlphaDiscriminantRowTableJoint6412.r5.form),(18982431920257702200,AlphaDiscriminantRowTableJoint6412.r6.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r8.form),(4302684568591745832,AlphaDiscriminantRowTableJoint6412.r11.form),(2024792738160821568,AlphaDiscriminantRowTableJoint6412.r12.form),(-1518594553620616176,AlphaDiscriminantRowTableJoint6412.r13.form),(379648638405154044,AlphaDiscriminantRowTableJoint6412.r15.form),(379648638405154044,AlphaDiscriminantRowTableJoint6412.r16.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r17.form),(759297276810308088,AlphaDiscriminantRowTableJoint6412.r18.form),(1518594553620616176,AlphaDiscriminantRowTableJoint6412.r22.form),(632747730675256740,AlphaDiscriminantRowTableJoint6412.r24.form),(3163738653376283700,AlphaDiscriminantRowTableJoint6412.r25.form),(61,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 693025107672719867874 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,23002440109398638994),(1,2009234717775048674),(3,314554095132762676),(4,314454709976432484),(5,-15439044628476264456),(6,18982431920257702200),(8,1265495461350513480),(9,1518594553620616176),(11,4302684568591745832),(12,1265495461350513480),(13,-1518594553620616176),(15,379648638405154044),(16,379648638405154044),(17,506198184540205392),(18,759297276810308088),(23,759297276810308088),(24,632747730675256740),(25,3163738653376283700),(30,61)]
private def b0wq : List (ℤ × Form) := [(23002440109398638994,AlphaDiscriminantRowTableJoint6412.r0.form),(2009234717775048674,AlphaDiscriminantRowTableJoint6412.r1.form),(314554095132762676,AlphaDiscriminantRowTableJoint6412.r3.form),(314454709976432484,AlphaDiscriminantRowTableJoint6412.r4.form),(-15439044628476264456,AlphaDiscriminantRowTableJoint6412.r5.form),(18982431920257702200,AlphaDiscriminantRowTableJoint6412.r6.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r8.form),(1518594553620616176,AlphaDiscriminantRowTableJoint6412.r9.form),(4302684568591745832,AlphaDiscriminantRowTableJoint6412.r11.form),(1265495461350513480,AlphaDiscriminantRowTableJoint6412.r12.form),(-1518594553620616176,AlphaDiscriminantRowTableJoint6412.r13.form),(379648638405154044,AlphaDiscriminantRowTableJoint6412.r15.form),(379648638405154044,AlphaDiscriminantRowTableJoint6412.r16.form),(506198184540205392,AlphaDiscriminantRowTableJoint6412.r17.form),(759297276810308088,AlphaDiscriminantRowTableJoint6412.r18.form),(759297276810308088,AlphaDiscriminantRowTableJoint6412.r23.form),(632747730675256740,AlphaDiscriminantRowTableJoint6412.r24.form),(3163738653376283700,AlphaDiscriminantRowTableJoint6412.r25.form),(61,AlphaDiscriminantRowTableJoint6412.r30.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 693025107672719867874 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
end alphaDiscriminantJoint6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaDiscriminant

-- merged module BetaKernelAlphaDiscriminantRows
section Merged_BetaKernelAlphaDiscriminantRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
open AlphaDiscriminantRowTableJoint6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 17)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 19)) ≤ ((x 15) + ((2 : ℚ) * (x 18))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((3 : ℚ) * (x 3))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 19)) + (x 15) + ((23 : ℚ) * (x 3)) + ((-20 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((124404419 : ℚ) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-(2 : ℚ))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((129647294 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(698165851770936313454724 : ℚ)) + ((126549558239940942 : ℚ) * (x 2)) + ((344137850645823496 : ℚ) * (x 4)) + ((172062380156618848 : ℚ) * (x 5)) + ((-(132226848912370408 : ℚ)) * (x 6)) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(698160439783144723142382 : ℚ)) + ((126549546194681346 : ℚ) * (x 2)) + ((344138295487208242 : ℚ) * (x 4)) + ((172062841376425386 : ℚ) * (x 5)) + ((-(132207456342103400 : ℚ)) * (x 6)) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1396331702883928609971498 : ℚ)) + ((253099116360621888 : ℚ) * (x 2)) + ((688275700967334462 : ℚ) * (x 4)) + ((344124760151087758 : ℚ) * (x 5)) + ((-(264453697700131708 : ℚ)) * (x 6)) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1396320878908345429346814 : ℚ)) + ((253099092270102696 : ℚ) * (x 2)) + ((688276590650103954 : ℚ) * (x 4)) + ((344125682590700834 : ℚ) * (x 5)) + ((-(264414912559597692 : ℚ)) * (x 6)) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaDiscriminantJoint6412.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate25 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate26 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate27 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate28 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate30 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminantJoint6412.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminantJoint6412.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaDiscriminantJoint6412.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaDiscriminantJoint6412.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u <;> rcases rows3 with v|v
  · exact exclude_case0 x hx rows p h u v
  · exact exclude_case1 x hx rows p h u v
  · exact exclude_case2 x hx rows p h u v
  · exact exclude_case3 x hx rows p h u v
  · exact exclude_case4 x hx rows p h u v
  · exact exclude_case5 x hx rows p h u v
  · exact exclude_case6 x hx rows p h u v
  · exact exclude_case7 x hx rows p h u v
  · exact exclude_case8 x hx rows p h u v
  · exact exclude_case9 x hx rows p h u v
  · exact exclude_case10 x hx rows p h u v
  · exact exclude_case11 x hx rows p h u v
  · exact exclude_case12 x hx rows p h u v
  · exact exclude_case13 x hx rows p h u v
  · exact exclude_case14 x hx rows p h u v
  · exact exclude_case15 x hx rows p h u v
  · exact exclude_case16 x hx rows p h u v
  · exact exclude_case17 x hx rows p h u v
  · exact exclude_case18 x hx rows p h u v
  · exact exclude_case19 x hx rows p h u v
  · exact exclude_case20 x hx rows p h u v
  · exact exclude_case21 x hx rows p h u v
  · exact exclude_case22 x hx rows p h u v
  · exact exclude_case23 x hx rows p h u v
  · exact exclude_case24 x hx rows p h u v
  · exact exclude_case25 x hx rows p h u v
  · exact exclude_case26 x hx rows p h u v
  · exact exclude_case27 x hx rows p h u v
  · exact exclude_case28 x hx rows p h u v
  · exact exclude_case29 x hx rows p h u v
  · exact exclude_case30 x hx rows p h u v
  · exact exclude_case31 x hx rows p h u v
  · exact exclude_case32 x hx rows p h u v
  · exact exclude_case33 x hx rows p h u v
  · exact exclude_case34 x hx rows p h u v
  · exact exclude_case35 x hx rows p h u v
  · exact exclude_case36 x hx rows p h u v
  · exact exclude_case37 x hx rows p h u v
  · exact exclude_case38 x hx rows p h u v
  · exact exclude_case39 x hx rows p h u v
  · exact exclude_case40 x hx rows p h u v
  · exact exclude_case41 x hx rows p h u v
  · exact exclude_case42 x hx rows p h u v
  · exact exclude_case43 x hx rows p h u v
  · exact exclude_case44 x hx rows p h u v
  · exact exclude_case45 x hx rows p h u v
  · exact exclude_case46 x hx rows p h u v
  · exact exclude_case47 x hx rows p h u v
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412

end Merged_BetaKernelAlphaDiscriminantRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  classical
  by_contra no
  simp only [PriceFailure,not_or] at no
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := no
  unfold Predicate19 at h₁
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
