import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaDiscriminant
section Merged_BetaKernelAlphaDiscriminant
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaDiscriminantRowTable6412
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
def r19 : Row := ⟨(n 135452963 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n 0 (n (-510) z z) (n 9998 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 140695838 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n (-1) (n (-510) z z) (n 9998 z z))), .lt⟩
def r27 : Row := ⟨(n (-894668905320728047120792) (n 0 (n 0 (n 423029410150 z z) z) (n 220483474221740296 z z)) (n 162167949260908088 (n 440982489967405162 z z) (n (-166971818988835070) z z))), .le⟩
def r28 : Row := ⟨(n (-894662139479549780448992) (n 0 (n 0 (n 1022409196480 z z) z) (n 220484054578246922 z z)) (n 162167935268978936 (n 440983051299254646 z z) (n (-166943122606248200) z z))), .le⟩
def r29 : Row := ⟨(n (-1789337809877180816991458) (n 0 (n 0 (n 846058820300 z z) z) (n 440966948255131288 z z)) (n 324335898383282224 (n 881964979558098078 z z) (n (-333943637835033766) z z))), .le⟩
def r30 : Row := ⟨(n (-1789324278194824283647858) (n 0 (n 0 (n 2044818392960 z z) z) (n 440968108968144540 z z)) (n 324335870399423920 (n 881966102221797046 z z) (n (-333886245069860026) z z))), .le⟩
end AlphaDiscriminantRowTable6412
namespace alphaDiscriminant6412
open AlphaDiscriminantRowTable6412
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
private def b0w : Weights := [(2,12208),(4,510),(6,-510),(7,646),(8,68),(9,68),(10,170),(11,170),(14,68),(15,17),(16,17),(18,34),(19,1),(20,170)]
private def b0wq : List (ℤ × Form) := [(12208,AlphaDiscriminantRowTable6412.r2.form),(510,AlphaDiscriminantRowTable6412.r4.form),(-510,AlphaDiscriminantRowTable6412.r6.form),(646,AlphaDiscriminantRowTable6412.r7.form),(68,AlphaDiscriminantRowTable6412.r8.form),(68,AlphaDiscriminantRowTable6412.r9.form),(170,AlphaDiscriminantRowTable6412.r10.form),(170,AlphaDiscriminantRowTable6412.r11.form),(68,AlphaDiscriminantRowTable6412.r14.form),(17,AlphaDiscriminantRowTable6412.r15.form),(17,AlphaDiscriminantRowTable6412.r16.form),(34,AlphaDiscriminantRowTable6412.r18.form),(1,AlphaDiscriminantRowTable6412.r19.form),(170,AlphaDiscriminantRowTable6412.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 9364966 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,12208),(4,510),(6,-510),(7,646),(8,68),(9,68),(10,170),(11,170),(14,68),(15,17),(16,17),(18,34),(19,1),(20,170)]
private def b0wq : List (ℤ × Form) := [(12208,AlphaDiscriminantRowTable6412.r2.form),(510,AlphaDiscriminantRowTable6412.r4.form),(-510,AlphaDiscriminantRowTable6412.r6.form),(646,AlphaDiscriminantRowTable6412.r7.form),(68,AlphaDiscriminantRowTable6412.r8.form),(68,AlphaDiscriminantRowTable6412.r9.form),(170,AlphaDiscriminantRowTable6412.r10.form),(170,AlphaDiscriminantRowTable6412.r11.form),(68,AlphaDiscriminantRowTable6412.r14.form),(17,AlphaDiscriminantRowTable6412.r15.form),(17,AlphaDiscriminantRowTable6412.r16.form),(34,AlphaDiscriminantRowTable6412.r18.form),(1,AlphaDiscriminantRowTable6412.r19.form),(170,AlphaDiscriminantRowTable6412.r20.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 9364966 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,12208),(4,510),(6,-510),(7,646),(8,68),(10,187),(11,170),(12,17),(13,-68),(15,17),(16,17),(18,34),(19,1),(20,136),(22,68),(24,34)]
private def b0wq : List (ℤ × Form) := [(12208,AlphaDiscriminantRowTable6412.r2.form),(510,AlphaDiscriminantRowTable6412.r4.form),(-510,AlphaDiscriminantRowTable6412.r6.form),(646,AlphaDiscriminantRowTable6412.r7.form),(68,AlphaDiscriminantRowTable6412.r8.form),(187,AlphaDiscriminantRowTable6412.r10.form),(170,AlphaDiscriminantRowTable6412.r11.form),(17,AlphaDiscriminantRowTable6412.r12.form),(-68,AlphaDiscriminantRowTable6412.r13.form),(17,AlphaDiscriminantRowTable6412.r15.form),(17,AlphaDiscriminantRowTable6412.r16.form),(34,AlphaDiscriminantRowTable6412.r18.form),(1,AlphaDiscriminantRowTable6412.r19.form),(136,AlphaDiscriminantRowTable6412.r20.form),(68,AlphaDiscriminantRowTable6412.r22.form),(34,AlphaDiscriminantRowTable6412.r24.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 9364949 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,12208),(4,510),(6,-510),(7,646),(8,68),(9,68),(10,170),(11,170),(14,68),(15,17),(16,17),(18,34),(19,1),(20,170)]
private def b0wq : List (ℤ × Form) := [(12208,AlphaDiscriminantRowTable6412.r2.form),(510,AlphaDiscriminantRowTable6412.r4.form),(-510,AlphaDiscriminantRowTable6412.r6.form),(646,AlphaDiscriminantRowTable6412.r7.form),(68,AlphaDiscriminantRowTable6412.r8.form),(68,AlphaDiscriminantRowTable6412.r9.form),(170,AlphaDiscriminantRowTable6412.r10.form),(170,AlphaDiscriminantRowTable6412.r11.form),(68,AlphaDiscriminantRowTable6412.r14.form),(17,AlphaDiscriminantRowTable6412.r15.form),(17,AlphaDiscriminantRowTable6412.r16.form),(34,AlphaDiscriminantRowTable6412.r18.form),(1,AlphaDiscriminantRowTable6412.r19.form),(170,AlphaDiscriminantRowTable6412.r20.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 9364966 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,24416),(4,1020),(6,-1020),(7,1292),(8,136),(9,136),(11,425),(12,85),(14,136),(15,34),(16,34),(18,68),(19,2),(21,85),(25,255)]
private def b0wq : List (ℤ × Form) := [(24416,AlphaDiscriminantRowTable6412.r2.form),(1020,AlphaDiscriminantRowTable6412.r4.form),(-1020,AlphaDiscriminantRowTable6412.r6.form),(1292,AlphaDiscriminantRowTable6412.r7.form),(136,AlphaDiscriminantRowTable6412.r8.form),(136,AlphaDiscriminantRowTable6412.r9.form),(425,AlphaDiscriminantRowTable6412.r11.form),(85,AlphaDiscriminantRowTable6412.r12.form),(136,AlphaDiscriminantRowTable6412.r14.form),(34,AlphaDiscriminantRowTable6412.r15.form),(34,AlphaDiscriminantRowTable6412.r16.form),(68,AlphaDiscriminantRowTable6412.r18.form),(2,AlphaDiscriminantRowTable6412.r19.form),(85,AlphaDiscriminantRowTable6412.r21.form),(255,AlphaDiscriminantRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 18729762 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,24416),(4,1020),(6,-1020),(7,1292),(8,136),(9,136),(11,425),(12,85),(14,136),(15,34),(16,34),(18,68),(19,2),(21,85),(25,255)]
private def b0wq : List (ℤ × Form) := [(24416,AlphaDiscriminantRowTable6412.r2.form),(1020,AlphaDiscriminantRowTable6412.r4.form),(-1020,AlphaDiscriminantRowTable6412.r6.form),(1292,AlphaDiscriminantRowTable6412.r7.form),(136,AlphaDiscriminantRowTable6412.r8.form),(136,AlphaDiscriminantRowTable6412.r9.form),(425,AlphaDiscriminantRowTable6412.r11.form),(85,AlphaDiscriminantRowTable6412.r12.form),(136,AlphaDiscriminantRowTable6412.r14.form),(34,AlphaDiscriminantRowTable6412.r15.form),(34,AlphaDiscriminantRowTable6412.r16.form),(68,AlphaDiscriminantRowTable6412.r18.form),(2,AlphaDiscriminantRowTable6412.r19.form),(85,AlphaDiscriminantRowTable6412.r21.form),(255,AlphaDiscriminantRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 18729762 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,572416),(4,23970),(6,-23970),(7,31110),(8,2550),(11,8670),(12,4080),(13,-3060),(15,765),(16,765),(17,1020),(18,1530),(19,47),(22,3060),(24,1275),(25,6375)]
private def b0wq : List (ℤ × Form) := [(572416,AlphaDiscriminantRowTable6412.r2.form),(23970,AlphaDiscriminantRowTable6412.r4.form),(-23970,AlphaDiscriminantRowTable6412.r6.form),(31110,AlphaDiscriminantRowTable6412.r7.form),(2550,AlphaDiscriminantRowTable6412.r8.form),(8670,AlphaDiscriminantRowTable6412.r11.form),(4080,AlphaDiscriminantRowTable6412.r12.form),(-3060,AlphaDiscriminantRowTable6412.r13.form),(765,AlphaDiscriminantRowTable6412.r15.form),(765,AlphaDiscriminantRowTable6412.r16.form),(1020,AlphaDiscriminantRowTable6412.r17.form),(1530,AlphaDiscriminantRowTable6412.r18.form),(47,AlphaDiscriminantRowTable6412.r19.form),(3060,AlphaDiscriminantRowTable6412.r22.form),(1275,AlphaDiscriminantRowTable6412.r24.form),(6375,AlphaDiscriminantRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 294247366 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,572416),(4,23970),(6,-23970),(7,31110),(8,2550),(9,3060),(11,8670),(12,2550),(13,-3060),(15,765),(16,765),(17,1020),(18,1530),(19,47),(23,1530),(24,1275),(25,6375)]
private def b0wq : List (ℤ × Form) := [(572416,AlphaDiscriminantRowTable6412.r2.form),(23970,AlphaDiscriminantRowTable6412.r4.form),(-23970,AlphaDiscriminantRowTable6412.r6.form),(31110,AlphaDiscriminantRowTable6412.r7.form),(2550,AlphaDiscriminantRowTable6412.r8.form),(3060,AlphaDiscriminantRowTable6412.r9.form),(8670,AlphaDiscriminantRowTable6412.r11.form),(2550,AlphaDiscriminantRowTable6412.r12.form),(-3060,AlphaDiscriminantRowTable6412.r13.form),(765,AlphaDiscriminantRowTable6412.r15.form),(765,AlphaDiscriminantRowTable6412.r16.form),(1020,AlphaDiscriminantRowTable6412.r17.form),(1530,AlphaDiscriminantRowTable6412.r18.form),(47,AlphaDiscriminantRowTable6412.r19.form),(1530,AlphaDiscriminantRowTable6412.r23.form),(1275,AlphaDiscriminantRowTable6412.r24.form),(6375,AlphaDiscriminantRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 294247366 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(9,1016),(10,2540),(11,2540),(14,1016),(15,254),(16,254),(18,508),(20,2540),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(1016,AlphaDiscriminantRowTable6412.r9.form),(2540,AlphaDiscriminantRowTable6412.r10.form),(2540,AlphaDiscriminantRowTable6412.r11.form),(1016,AlphaDiscriminantRowTable6412.r14.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(2540,AlphaDiscriminantRowTable6412.r20.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 139956221 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(9,1016),(10,2540),(11,2540),(14,1016),(15,254),(16,254),(18,508),(20,2540),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(1016,AlphaDiscriminantRowTable6412.r9.form),(2540,AlphaDiscriminantRowTable6412.r10.form),(2540,AlphaDiscriminantRowTable6412.r11.form),(1016,AlphaDiscriminantRowTable6412.r14.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(2540,AlphaDiscriminantRowTable6412.r20.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 139956221 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(10,2794),(11,2540),(12,254),(13,-1016),(15,254),(16,254),(18,508),(20,2032),(22,1016),(24,508),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(2794,AlphaDiscriminantRowTable6412.r10.form),(2540,AlphaDiscriminantRowTable6412.r11.form),(254,AlphaDiscriminantRowTable6412.r12.form),(-1016,AlphaDiscriminantRowTable6412.r13.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(2032,AlphaDiscriminantRowTable6412.r20.form),(1016,AlphaDiscriminantRowTable6412.r22.form),(508,AlphaDiscriminantRowTable6412.r24.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 139955967 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(9,1016),(10,2540),(11,2540),(14,1016),(15,254),(16,254),(18,508),(20,2540),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(1016,AlphaDiscriminantRowTable6412.r9.form),(2540,AlphaDiscriminantRowTable6412.r10.form),(2540,AlphaDiscriminantRowTable6412.r11.form),(1016,AlphaDiscriminantRowTable6412.r14.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(2540,AlphaDiscriminantRowTable6412.r20.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 139956221 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(9,1016),(11,3175),(12,635),(14,1016),(15,254),(16,254),(18,508),(21,635),(25,1905),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(1016,AlphaDiscriminantRowTable6412.r9.form),(3175,AlphaDiscriminantRowTable6412.r11.form),(635,AlphaDiscriminantRowTable6412.r12.form),(1016,AlphaDiscriminantRowTable6412.r14.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(635,AlphaDiscriminantRowTable6412.r21.form),(1905,AlphaDiscriminantRowTable6412.r25.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 139954951 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,183080),(4,7650),(5,15),(6,-7650),(7,9667),(8,1016),(9,1016),(11,3175),(12,635),(14,1016),(15,254),(16,254),(18,508),(21,635),(25,1905),(26,15)]
private def b0wq : List (ℤ × Form) := [(183080,AlphaDiscriminantRowTable6412.r2.form),(7650,AlphaDiscriminantRowTable6412.r4.form),(15,AlphaDiscriminantRowTable6412.r5.form),(-7650,AlphaDiscriminantRowTable6412.r6.form),(9667,AlphaDiscriminantRowTable6412.r7.form),(1016,AlphaDiscriminantRowTable6412.r8.form),(1016,AlphaDiscriminantRowTable6412.r9.form),(3175,AlphaDiscriminantRowTable6412.r11.form),(635,AlphaDiscriminantRowTable6412.r12.form),(1016,AlphaDiscriminantRowTable6412.r14.form),(254,AlphaDiscriminantRowTable6412.r15.form),(254,AlphaDiscriminantRowTable6412.r16.form),(508,AlphaDiscriminantRowTable6412.r18.form),(635,AlphaDiscriminantRowTable6412.r21.form),(1905,AlphaDiscriminantRowTable6412.r25.form),(15,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 139954951 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,572296),(4,23970),(5,47),(6,-23970),(7,31035),(8,2540),(11,8636),(12,4064),(13,-3048),(15,762),(16,762),(17,1016),(18,1524),(22,3048),(24,1270),(25,6350),(26,47)]
private def b0wq : List (ℤ × Form) := [(572296,AlphaDiscriminantRowTable6412.r2.form),(23970,AlphaDiscriminantRowTable6412.r4.form),(47,AlphaDiscriminantRowTable6412.r5.form),(-23970,AlphaDiscriminantRowTable6412.r6.form),(31035,AlphaDiscriminantRowTable6412.r7.form),(2540,AlphaDiscriminantRowTable6412.r8.form),(8636,AlphaDiscriminantRowTable6412.r11.form),(4064,AlphaDiscriminantRowTable6412.r12.form),(-3048,AlphaDiscriminantRowTable6412.r13.form),(762,AlphaDiscriminantRowTable6412.r15.form),(762,AlphaDiscriminantRowTable6412.r16.form),(1016,AlphaDiscriminantRowTable6412.r17.form),(1524,AlphaDiscriminantRowTable6412.r18.form),(3048,AlphaDiscriminantRowTable6412.r22.form),(1270,AlphaDiscriminantRowTable6412.r24.form),(6350,AlphaDiscriminantRowTable6412.r25.form),(47,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 293195637 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,572296),(4,23970),(5,47),(6,-23970),(7,31035),(8,2540),(9,3048),(11,8636),(12,2540),(13,-3048),(15,762),(16,762),(17,1016),(18,1524),(23,1524),(24,1270),(25,6350),(26,47)]
private def b0wq : List (ℤ × Form) := [(572296,AlphaDiscriminantRowTable6412.r2.form),(23970,AlphaDiscriminantRowTable6412.r4.form),(47,AlphaDiscriminantRowTable6412.r5.form),(-23970,AlphaDiscriminantRowTable6412.r6.form),(31035,AlphaDiscriminantRowTable6412.r7.form),(2540,AlphaDiscriminantRowTable6412.r8.form),(3048,AlphaDiscriminantRowTable6412.r9.form),(8636,AlphaDiscriminantRowTable6412.r11.form),(2540,AlphaDiscriminantRowTable6412.r12.form),(-3048,AlphaDiscriminantRowTable6412.r13.form),(762,AlphaDiscriminantRowTable6412.r15.form),(762,AlphaDiscriminantRowTable6412.r16.form),(1016,AlphaDiscriminantRowTable6412.r17.form),(1524,AlphaDiscriminantRowTable6412.r18.form),(1524,AlphaDiscriminantRowTable6412.r23.form),(1270,AlphaDiscriminantRowTable6412.r24.form),(6350,AlphaDiscriminantRowTable6412.r25.form),(47,AlphaDiscriminantRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 293195637 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(9,324335898521816176),(10,810839746304540440),(11,810839746304540440),(14,324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(20,810839746304540440),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(324335898521816176,AlphaDiscriminantRowTable6412.r9.form),(810839746304540440,AlphaDiscriminantRowTable6412.r10.form),(810839746304540440,AlphaDiscriminantRowTable6412.r11.form),(324335898521816176,AlphaDiscriminantRowTable6412.r14.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(810839746304540440,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 5822619829934226218252 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(9,324335898521816176),(10,810839746304540440),(11,810839746304540440),(14,324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(20,810839746304540440),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(324335898521816176,AlphaDiscriminantRowTable6412.r9.form),(810839746304540440,AlphaDiscriminantRowTable6412.r10.form),(810839746304540440,AlphaDiscriminantRowTable6412.r11.form),(324335898521816176,AlphaDiscriminantRowTable6412.r14.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(810839746304540440,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 5822619829934226218252 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(10,891923720934994484),(11,810839746304540440),(12,81083974630454044),(13,-324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(20,648671797043632352),(22,324335898521816176),(24,162167949260908088),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(891923720934994484,AlphaDiscriminantRowTable6412.r10.form),(810839746304540440,AlphaDiscriminantRowTable6412.r11.form),(81083974630454044,AlphaDiscriminantRowTable6412.r12.form),(-324335898521816176,AlphaDiscriminantRowTable6412.r13.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(648671797043632352,AlphaDiscriminantRowTable6412.r20.form),(324335898521816176,AlphaDiscriminantRowTable6412.r22.form),(162167949260908088,AlphaDiscriminantRowTable6412.r24.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 5822538745959595764208 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(9,324335898521816176),(10,810839746304540440),(11,810839746304540440),(14,324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(20,810839746304540440),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(324335898521816176,AlphaDiscriminantRowTable6412.r9.form),(810839746304540440,AlphaDiscriminantRowTable6412.r10.form),(810839746304540440,AlphaDiscriminantRowTable6412.r11.form),(324335898521816176,AlphaDiscriminantRowTable6412.r14.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(810839746304540440,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 5822619829934226218252 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(9,324335898521816176),(11,1013549682880675550),(12,202709936576135110),(14,324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(21,202709936576135110),(25,608129809728405330),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(324335898521816176,AlphaDiscriminantRowTable6412.r9.form),(1013549682880675550,AlphaDiscriminantRowTable6412.r11.form),(202709936576135110,AlphaDiscriminantRowTable6412.r12.form),(324335898521816176,AlphaDiscriminantRowTable6412.r14.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(202709936576135110,AlphaDiscriminantRowTable6412.r21.form),(608129809728405330,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 5822214410061073948032 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,4648804476379812054),(1,459323177212179600),(2,70894424430295430),(3,8037558792850),(5,-3081191035957253672),(6,3729862833000886024),(8,324335898521816176),(9,324335898521816176),(11,1013549682880675550),(12,202709936576135110),(14,324335898521816176),(15,81083974630454044),(16,81083974630454044),(18,162167949260908088),(21,202709936576135110),(25,608129809728405330),(27,19)]
private def b0wq : List (ℤ × Form) := [(4648804476379812054,AlphaDiscriminantRowTable6412.r0.form),(459323177212179600,AlphaDiscriminantRowTable6412.r1.form),(70894424430295430,AlphaDiscriminantRowTable6412.r2.form),(8037558792850,AlphaDiscriminantRowTable6412.r3.form),(-3081191035957253672,AlphaDiscriminantRowTable6412.r5.form),(3729862833000886024,AlphaDiscriminantRowTable6412.r6.form),(324335898521816176,AlphaDiscriminantRowTable6412.r8.form),(324335898521816176,AlphaDiscriminantRowTable6412.r9.form),(1013549682880675550,AlphaDiscriminantRowTable6412.r11.form),(202709936576135110,AlphaDiscriminantRowTable6412.r12.form),(324335898521816176,AlphaDiscriminantRowTable6412.r14.form),(81083974630454044,AlphaDiscriminantRowTable6412.r15.form),(81083974630454044,AlphaDiscriminantRowTable6412.r16.form),(162167949260908088,AlphaDiscriminantRowTable6412.r18.form),(202709936576135110,AlphaDiscriminantRowTable6412.r21.form),(608129809728405330,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 5822214410061073948032 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,44212007080330824846),(1,3860687198874154368),(3,455281417046511440),(4,455204002664453990),(5,-29676734714746180104),(6,36487788583704319800),(8,2432519238913621320),(11,8270565412306312488),(12,3892030782261794112),(13,-2919023086696345584),(15,729755771674086396),(16,729755771674086396),(17,973007695565448528),(18,1459511543348172792),(22,2919023086696345584),(24,1216259619456810660),(25,6081298097284053300),(27,183)]
private def b0wq : List (ℤ × Form) := [(44212007080330824846,AlphaDiscriminantRowTable6412.r0.form),(3860687198874154368,AlphaDiscriminantRowTable6412.r1.form),(455281417046511440,AlphaDiscriminantRowTable6412.r3.form),(455204002664453990,AlphaDiscriminantRowTable6412.r4.form),(-29676734714746180104,AlphaDiscriminantRowTable6412.r5.form),(36487788583704319800,AlphaDiscriminantRowTable6412.r6.form),(2432519238913621320,AlphaDiscriminantRowTable6412.r8.form),(8270565412306312488,AlphaDiscriminantRowTable6412.r11.form),(3892030782261794112,AlphaDiscriminantRowTable6412.r12.form),(-2919023086696345584,AlphaDiscriminantRowTable6412.r13.form),(729755771674086396,AlphaDiscriminantRowTable6412.r15.form),(729755771674086396,AlphaDiscriminantRowTable6412.r16.form),(973007695565448528,AlphaDiscriminantRowTable6412.r17.form),(1459511543348172792,AlphaDiscriminantRowTable6412.r18.form),(2919023086696345584,AlphaDiscriminantRowTable6412.r22.form),(1216259619456810660,AlphaDiscriminantRowTable6412.r24.form),(6081298097284053300,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 7460592981122179307302 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,44212007080330824846),(1,3860687198874154368),(3,455281417046511440),(4,455204002664453990),(5,-29676734714746180104),(6,36487788583704319800),(8,2432519238913621320),(9,2919023086696345584),(11,8270565412306312488),(12,2432519238913621320),(13,-2919023086696345584),(15,729755771674086396),(16,729755771674086396),(17,973007695565448528),(18,1459511543348172792),(23,1459511543348172792),(24,1216259619456810660),(25,6081298097284053300),(27,183)]
private def b0wq : List (ℤ × Form) := [(44212007080330824846,AlphaDiscriminantRowTable6412.r0.form),(3860687198874154368,AlphaDiscriminantRowTable6412.r1.form),(455281417046511440,AlphaDiscriminantRowTable6412.r3.form),(455204002664453990,AlphaDiscriminantRowTable6412.r4.form),(-29676734714746180104,AlphaDiscriminantRowTable6412.r5.form),(36487788583704319800,AlphaDiscriminantRowTable6412.r6.form),(2432519238913621320,AlphaDiscriminantRowTable6412.r8.form),(2919023086696345584,AlphaDiscriminantRowTable6412.r9.form),(8270565412306312488,AlphaDiscriminantRowTable6412.r11.form),(2432519238913621320,AlphaDiscriminantRowTable6412.r12.form),(-2919023086696345584,AlphaDiscriminantRowTable6412.r13.form),(729755771674086396,AlphaDiscriminantRowTable6412.r15.form),(729755771674086396,AlphaDiscriminantRowTable6412.r16.form),(973007695565448528,AlphaDiscriminantRowTable6412.r17.form),(1459511543348172792,AlphaDiscriminantRowTable6412.r18.form),(1459511543348172792,AlphaDiscriminantRowTable6412.r23.form),(1216259619456810660,AlphaDiscriminantRowTable6412.r24.form),(6081298097284053300,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r27.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 7460592981122179307302 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(9,324335870537957872),(10,810839676344894680),(11,810839676344894680),(14,324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(20,810839676344894680),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(324335870537957872,AlphaDiscriminantRowTable6412.r9.form),(810839676344894680,AlphaDiscriminantRowTable6412.r10.form),(810839676344894680,AlphaDiscriminantRowTable6412.r11.form),(324335870537957872,AlphaDiscriminantRowTable6412.r14.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(810839676344894680,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 5949703653085539799252 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(9,324335870537957872),(10,810839676344894680),(11,810839676344894680),(14,324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(20,810839676344894680),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(324335870537957872,AlphaDiscriminantRowTable6412.r9.form),(810839676344894680,AlphaDiscriminantRowTable6412.r10.form),(810839676344894680,AlphaDiscriminantRowTable6412.r11.form),(324335870537957872,AlphaDiscriminantRowTable6412.r14.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(810839676344894680,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 5949703653085539799252 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(10,891923643979384148),(11,810839676344894680),(12,81083967634489468),(13,-324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(20,648671741075915744),(22,324335870537957872),(24,162167935268978936),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(891923643979384148,AlphaDiscriminantRowTable6412.r10.form),(810839676344894680,AlphaDiscriminantRowTable6412.r11.form),(81083967634489468,AlphaDiscriminantRowTable6412.r12.form),(-324335870537957872,AlphaDiscriminantRowTable6412.r13.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(648671741075915744,AlphaDiscriminantRowTable6412.r20.form),(324335870537957872,AlphaDiscriminantRowTable6412.r22.form),(162167935268978936,AlphaDiscriminantRowTable6412.r24.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 5949622569117905309784 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(9,324335870537957872),(10,810839676344894680),(11,810839676344894680),(14,324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(20,810839676344894680),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(324335870537957872,AlphaDiscriminantRowTable6412.r9.form),(810839676344894680,AlphaDiscriminantRowTable6412.r10.form),(810839676344894680,AlphaDiscriminantRowTable6412.r11.form),(324335870537957872,AlphaDiscriminantRowTable6412.r14.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(810839676344894680,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 5949703653085539799252 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(9,324335870537957872),(11,1013549595431118350),(12,202709919086223670),(14,324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(21,202709919086223670),(25,608129757258671010),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(324335870537957872,AlphaDiscriminantRowTable6412.r9.form),(1013549595431118350,AlphaDiscriminantRowTable6412.r11.form),(202709919086223670,AlphaDiscriminantRowTable6412.r12.form),(324335870537957872,AlphaDiscriminantRowTable6412.r14.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(202709919086223670,AlphaDiscriminantRowTable6412.r21.form),(608129757258671010,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 5949298233247367351912 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(0,4648815463499322746),(1,459334525800175990),(2,71439375860862920),(3,19425774733120),(5,-3081190770110599784),(6,3729862511186515528),(8,324335870537957872),(9,324335870537957872),(11,1013549595431118350),(12,202709919086223670),(14,324335870537957872),(15,81083967634489468),(16,81083967634489468),(18,162167935268978936),(21,202709919086223670),(25,608129757258671010),(28,19)]
private def b0wq : List (ℤ × Form) := [(4648815463499322746,AlphaDiscriminantRowTable6412.r0.form),(459334525800175990,AlphaDiscriminantRowTable6412.r1.form),(71439375860862920,AlphaDiscriminantRowTable6412.r2.form),(19425774733120,AlphaDiscriminantRowTable6412.r3.form),(-3081190770110599784,AlphaDiscriminantRowTable6412.r5.form),(3729862511186515528,AlphaDiscriminantRowTable6412.r6.form),(324335870537957872,AlphaDiscriminantRowTable6412.r8.form),(324335870537957872,AlphaDiscriminantRowTable6412.r9.form),(1013549595431118350,AlphaDiscriminantRowTable6412.r11.form),(202709919086223670,AlphaDiscriminantRowTable6412.r12.form),(324335870537957872,AlphaDiscriminantRowTable6412.r14.form),(81083967634489468,AlphaDiscriminantRowTable6412.r15.form),(81083967634489468,AlphaDiscriminantRowTable6412.r16.form),(162167935268978936,AlphaDiscriminantRowTable6412.r18.form),(202709919086223670,AlphaDiscriminantRowTable6412.r21.form),(608129757258671010,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 5949298233247367351912 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(0,44212112952243339618),(1,3860796552298926126),(3,453641463725359880),(4,453454362842404040),(5,-29676732154223145288),(6,36487785435520260600),(8,2432519029034684040),(11,8270564698717925736),(12,3892030446455494464),(13,-2919022834841620848),(15,729755708710405212),(16,729755708710405212),(17,973007611613873616),(18,1459511417420810424),(22,2919022834841620848),(24,1216259514517342020),(25,6081297572586710100),(28,183)]
private def b0wq : List (ℤ × Form) := [(44212112952243339618,AlphaDiscriminantRowTable6412.r0.form),(3860796552298926126,AlphaDiscriminantRowTable6412.r1.form),(453641463725359880,AlphaDiscriminantRowTable6412.r3.form),(453454362842404040,AlphaDiscriminantRowTable6412.r4.form),(-29676732154223145288,AlphaDiscriminantRowTable6412.r5.form),(36487785435520260600,AlphaDiscriminantRowTable6412.r6.form),(2432519029034684040,AlphaDiscriminantRowTable6412.r8.form),(8270564698717925736,AlphaDiscriminantRowTable6412.r11.form),(3892030446455494464,AlphaDiscriminantRowTable6412.r12.form),(-2919022834841620848,AlphaDiscriminantRowTable6412.r13.form),(729755708710405212,AlphaDiscriminantRowTable6412.r15.form),(729755708710405212,AlphaDiscriminantRowTable6412.r16.form),(973007611613873616,AlphaDiscriminantRowTable6412.r17.form),(1459511417420810424,AlphaDiscriminantRowTable6412.r18.form),(2919022834841620848,AlphaDiscriminantRowTable6412.r22.form),(1216259514517342020,AlphaDiscriminantRowTable6412.r24.form),(6081297572586710100,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 8768282699481535502740 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(0,44212112952243339618),(1,3860796552298926126),(3,453641463725359880),(4,453454362842404040),(5,-29676732154223145288),(6,36487785435520260600),(8,2432519029034684040),(9,2919022834841620848),(11,8270564698717925736),(12,2432519029034684040),(13,-2919022834841620848),(15,729755708710405212),(16,729755708710405212),(17,973007611613873616),(18,1459511417420810424),(23,1459511417420810424),(24,1216259514517342020),(25,6081297572586710100),(28,183)]
private def b0wq : List (ℤ × Form) := [(44212112952243339618,AlphaDiscriminantRowTable6412.r0.form),(3860796552298926126,AlphaDiscriminantRowTable6412.r1.form),(453641463725359880,AlphaDiscriminantRowTable6412.r3.form),(453454362842404040,AlphaDiscriminantRowTable6412.r4.form),(-29676732154223145288,AlphaDiscriminantRowTable6412.r5.form),(36487785435520260600,AlphaDiscriminantRowTable6412.r6.form),(2432519029034684040,AlphaDiscriminantRowTable6412.r8.form),(2919022834841620848,AlphaDiscriminantRowTable6412.r9.form),(8270564698717925736,AlphaDiscriminantRowTable6412.r11.form),(2432519029034684040,AlphaDiscriminantRowTable6412.r12.form),(-2919022834841620848,AlphaDiscriminantRowTable6412.r13.form),(729755708710405212,AlphaDiscriminantRowTable6412.r15.form),(729755708710405212,AlphaDiscriminantRowTable6412.r16.form),(973007611613873616,AlphaDiscriminantRowTable6412.r17.form),(1459511417420810424,AlphaDiscriminantRowTable6412.r18.form),(1459511417420810424,AlphaDiscriminantRowTable6412.r23.form),(1216259514517342020,AlphaDiscriminantRowTable6412.r24.form),(6081297572586710100,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r28.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 8768282699481535502740 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(9,648671796766564448),(10,1621679491916411120),(11,1621679491916411120),(14,648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(20,1621679491916411120),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(648671796766564448,AlphaDiscriminantRowTable6412.r9.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r10.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r11.form),(648671796766564448,AlphaDiscriminantRowTable6412.r14.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 11645239654769653325698 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(9,648671796766564448),(10,1621679491916411120),(11,1621679491916411120),(14,648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(20,1621679491916411120),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(648671796766564448,AlphaDiscriminantRowTable6412.r9.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r10.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r11.form),(648671796766564448,AlphaDiscriminantRowTable6412.r14.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 11645239654769653325698 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(10,1783847441108052232),(11,1621679491916411120),(12,162167949191641112),(13,-648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(20,1297343593533128896),(22,648671796766564448),(24,324335898383282224),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(1783847441108052232,AlphaDiscriminantRowTable6412.r10.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r11.form),(162167949191641112,AlphaDiscriminantRowTable6412.r12.form),(-648671796766564448,AlphaDiscriminantRowTable6412.r13.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(1297343593533128896,AlphaDiscriminantRowTable6412.r20.form),(648671796766564448,AlphaDiscriminantRowTable6412.r22.form),(324335898383282224,AlphaDiscriminantRowTable6412.r24.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 11645077486820461684586 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(9,648671796766564448),(10,1621679491916411120),(11,1621679491916411120),(14,648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(20,1621679491916411120),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(648671796766564448,AlphaDiscriminantRowTable6412.r9.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r10.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r11.form),(648671796766564448,AlphaDiscriminantRowTable6412.r14.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(1621679491916411120,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 11645239654769653325698 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(9,648671796766564448),(11,2027099364895513900),(12,405419872979102780),(14,648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(21,405419872979102780),(25,1216259618937308340),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(648671796766564448,AlphaDiscriminantRowTable6412.r9.form),(2027099364895513900,AlphaDiscriminantRowTable6412.r11.form),(405419872979102780,AlphaDiscriminantRowTable6412.r12.form),(648671796766564448,AlphaDiscriminantRowTable6412.r14.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(405419872979102780,AlphaDiscriminantRowTable6412.r21.form),(1216259618937308340,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 11644428815023695120138 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(0,9297608948788372330),(1,918646354032003320),(2,141788848800002926),(3,16075117585700),(5,-6162382069282362256),(6,7459725662815491152),(8,648671796766564448),(9,648671796766564448),(11,2027099364895513900),(12,405419872979102780),(14,648671796766564448),(15,162167949191641112),(16,162167949191641112),(18,324335898383282224),(21,405419872979102780),(25,1216259618937308340),(29,19)]
private def b0wq : List (ℤ × Form) := [(9297608948788372330,AlphaDiscriminantRowTable6412.r0.form),(918646354032003320,AlphaDiscriminantRowTable6412.r1.form),(141788848800002926,AlphaDiscriminantRowTable6412.r2.form),(16075117585700,AlphaDiscriminantRowTable6412.r3.form),(-6162382069282362256,AlphaDiscriminantRowTable6412.r5.form),(7459725662815491152,AlphaDiscriminantRowTable6412.r6.form),(648671796766564448,AlphaDiscriminantRowTable6412.r8.form),(648671796766564448,AlphaDiscriminantRowTable6412.r9.form),(2027099364895513900,AlphaDiscriminantRowTable6412.r11.form),(405419872979102780,AlphaDiscriminantRowTable6412.r12.form),(648671796766564448,AlphaDiscriminantRowTable6412.r14.form),(162167949191641112,AlphaDiscriminantRowTable6412.r15.form),(162167949191641112,AlphaDiscriminantRowTable6412.r16.form),(324335898383282224,AlphaDiscriminantRowTable6412.r18.form),(405419872979102780,AlphaDiscriminantRowTable6412.r21.form),(1216259618937308340,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 11644428815023695120138 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(0,88424014122893447874),(1,7721374394450525304),(3,910562833704241186),(4,910408004940126286),(5,-59353469404140646992),(6,72975577136238500400),(8,4865038475749233360),(11,16541130817547393424),(12,7784061561198773376),(13,-5838046170899080032),(15,1459511542724770008),(16,1459511542724770008),(17,1946015390299693344),(18,2919023085449540016),(22,5838046170899080032),(24,2432519237874616680),(25,12162596189373083400),(29,183)]
private def b0wq : List (ℤ × Form) := [(88424014122893447874,AlphaDiscriminantRowTable6412.r0.form),(7721374394450525304,AlphaDiscriminantRowTable6412.r1.form),(910562833704241186,AlphaDiscriminantRowTable6412.r3.form),(910408004940126286,AlphaDiscriminantRowTable6412.r4.form),(-59353469404140646992,AlphaDiscriminantRowTable6412.r5.form),(72975577136238500400,AlphaDiscriminantRowTable6412.r6.form),(4865038475749233360,AlphaDiscriminantRowTable6412.r8.form),(16541130817547393424,AlphaDiscriminantRowTable6412.r11.form),(7784061561198773376,AlphaDiscriminantRowTable6412.r12.form),(-5838046170899080032,AlphaDiscriminantRowTable6412.r13.form),(1459511542724770008,AlphaDiscriminantRowTable6412.r15.form),(1459511542724770008,AlphaDiscriminantRowTable6412.r16.form),(1946015390299693344,AlphaDiscriminantRowTable6412.r17.form),(2919023085449540016,AlphaDiscriminantRowTable6412.r18.form),(5838046170899080032,AlphaDiscriminantRowTable6412.r22.form),(2432519237874616680,AlphaDiscriminantRowTable6412.r24.form),(12162596189373083400,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 14921185954665552544724 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(0,88424014122893447874),(1,7721374394450525304),(3,910562833704241186),(4,910408004940126286),(5,-59353469404140646992),(6,72975577136238500400),(8,4865038475749233360),(9,5838046170899080032),(11,16541130817547393424),(12,4865038475749233360),(13,-5838046170899080032),(15,1459511542724770008),(16,1459511542724770008),(17,1946015390299693344),(18,2919023085449540016),(23,2919023085449540016),(24,2432519237874616680),(25,12162596189373083400),(29,183)]
private def b0wq : List (ℤ × Form) := [(88424014122893447874,AlphaDiscriminantRowTable6412.r0.form),(7721374394450525304,AlphaDiscriminantRowTable6412.r1.form),(910562833704241186,AlphaDiscriminantRowTable6412.r3.form),(910408004940126286,AlphaDiscriminantRowTable6412.r4.form),(-59353469404140646992,AlphaDiscriminantRowTable6412.r5.form),(72975577136238500400,AlphaDiscriminantRowTable6412.r6.form),(4865038475749233360,AlphaDiscriminantRowTable6412.r8.form),(5838046170899080032,AlphaDiscriminantRowTable6412.r9.form),(16541130817547393424,AlphaDiscriminantRowTable6412.r11.form),(4865038475749233360,AlphaDiscriminantRowTable6412.r12.form),(-5838046170899080032,AlphaDiscriminantRowTable6412.r13.form),(1459511542724770008,AlphaDiscriminantRowTable6412.r15.form),(1459511542724770008,AlphaDiscriminantRowTable6412.r16.form),(1946015390299693344,AlphaDiscriminantRowTable6412.r17.form),(2919023085449540016,AlphaDiscriminantRowTable6412.r18.form),(2919023085449540016,AlphaDiscriminantRowTable6412.r23.form),(2432519237874616680,AlphaDiscriminantRowTable6412.r24.form),(12162596189373083400,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r29.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 14921185954665552544724 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(9,648671740798847840),(10,1621679351997119600),(11,1621679351997119600),(14,648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(20,1621679351997119600),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(648671740798847840,AlphaDiscriminantRowTable6412.r9.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r10.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r11.form),(648671740798847840,AlphaDiscriminantRowTable6412.r14.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 11899407301072280487698 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(9,648671740798847840),(10,1621679351997119600),(11,1621679351997119600),(14,648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(20,1621679351997119600),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(648671740798847840,AlphaDiscriminantRowTable6412.r9.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r10.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r11.form),(648671740798847840,AlphaDiscriminantRowTable6412.r14.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 11899407301072280487698 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(10,1783847287196831560),(11,1621679351997119600),(12,162167935199711960),(13,-648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(20,1297343481597695680),(22,648671740798847840),(24,324335870399423920),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(1783847287196831560,AlphaDiscriminantRowTable6412.r10.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r11.form),(162167935199711960,AlphaDiscriminantRowTable6412.r12.form),(-648671740798847840,AlphaDiscriminantRowTable6412.r13.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(1297343481597695680,AlphaDiscriminantRowTable6412.r20.form),(648671740798847840,AlphaDiscriminantRowTable6412.r22.form),(324335870399423920,AlphaDiscriminantRowTable6412.r24.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 11899245133137080775738 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(9,648671740798847840),(10,1621679351997119600),(11,1621679351997119600),(14,648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(20,1621679351997119600),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(648671740798847840,AlphaDiscriminantRowTable6412.r9.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r10.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r11.form),(648671740798847840,AlphaDiscriminantRowTable6412.r14.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(1621679351997119600,AlphaDiscriminantRowTable6412.r20.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 11899407301072280487698 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(9,648671740798847840),(11,2027099189996399500),(12,405419837999279900),(14,648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(21,405419837999279900),(25,1216259513997839700),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(648671740798847840,AlphaDiscriminantRowTable6412.r9.form),(2027099189996399500,AlphaDiscriminantRowTable6412.r11.form),(405419837999279900,AlphaDiscriminantRowTable6412.r12.form),(648671740798847840,AlphaDiscriminantRowTable6412.r14.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(405419837999279900,AlphaDiscriminantRowTable6412.r21.form),(1216259513997839700,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 11898596461396281927898 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(0,9297630923027393714),(1,918669051207996100),(2,142878751661137906),(3,38851549466240),(5,-6162381537589054480),(6,7459725019186750160),(8,648671740798847840),(9,648671740798847840),(11,2027099189996399500),(12,405419837999279900),(14,648671740798847840),(15,162167935199711960),(16,162167935199711960),(18,324335870399423920),(21,405419837999279900),(25,1216259513997839700),(30,19)]
private def b0wq : List (ℤ × Form) := [(9297630923027393714,AlphaDiscriminantRowTable6412.r0.form),(918669051207996100,AlphaDiscriminantRowTable6412.r1.form),(142878751661137906,AlphaDiscriminantRowTable6412.r2.form),(38851549466240,AlphaDiscriminantRowTable6412.r3.form),(-6162381537589054480,AlphaDiscriminantRowTable6412.r5.form),(7459725019186750160,AlphaDiscriminantRowTable6412.r6.form),(648671740798847840,AlphaDiscriminantRowTable6412.r8.form),(648671740798847840,AlphaDiscriminantRowTable6412.r9.form),(2027099189996399500,AlphaDiscriminantRowTable6412.r11.form),(405419837999279900,AlphaDiscriminantRowTable6412.r12.form),(648671740798847840,AlphaDiscriminantRowTable6412.r14.form),(162167935199711960,AlphaDiscriminantRowTable6412.r15.form),(162167935199711960,AlphaDiscriminantRowTable6412.r16.form),(324335870399423920,AlphaDiscriminantRowTable6412.r18.form),(405419837999279900,AlphaDiscriminantRowTable6412.r21.form),(1216259513997839700,AlphaDiscriminantRowTable6412.r25.form),(19,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 11898596461396281927898 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(0,88424225866718477418),(1,7721593101300068820),(3,907282927061938066),(4,906908725296026386),(5,-59353464283094577360),(6,72975570839870382000),(8,4865038055991358800),(11,16541129390370619920),(12,7784060889586174080),(13,-5838045667189630560),(15,1459511416797407640),(16,1459511416797407640),(17,1946015222396543520),(18,2919022833594815280),(22,5838045667189630560),(24,2432519027995679400),(25,12162595139978397000),(30,183)]
private def b0wq : List (ℤ × Form) := [(88424225866718477418,AlphaDiscriminantRowTable6412.r0.form),(7721593101300068820,AlphaDiscriminantRowTable6412.r1.form),(907282927061938066,AlphaDiscriminantRowTable6412.r3.form),(906908725296026386,AlphaDiscriminantRowTable6412.r4.form),(-59353464283094577360,AlphaDiscriminantRowTable6412.r5.form),(72975570839870382000,AlphaDiscriminantRowTable6412.r6.form),(4865038055991358800,AlphaDiscriminantRowTable6412.r8.form),(16541129390370619920,AlphaDiscriminantRowTable6412.r11.form),(7784060889586174080,AlphaDiscriminantRowTable6412.r12.form),(-5838045667189630560,AlphaDiscriminantRowTable6412.r13.form),(1459511416797407640,AlphaDiscriminantRowTable6412.r15.form),(1459511416797407640,AlphaDiscriminantRowTable6412.r16.form),(1946015222396543520,AlphaDiscriminantRowTable6412.r17.form),(2919022833594815280,AlphaDiscriminantRowTable6412.r18.form),(5838045667189630560,AlphaDiscriminantRowTable6412.r22.form),(2432519027995679400,AlphaDiscriminantRowTable6412.r24.form),(12162595139978397000,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 17536565391384264935600 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(0,88424225866718477418),(1,7721593101300068820),(3,907282927061938066),(4,906908725296026386),(5,-59353464283094577360),(6,72975570839870382000),(8,4865038055991358800),(9,5838045667189630560),(11,16541129390370619920),(12,4865038055991358800),(13,-5838045667189630560),(15,1459511416797407640),(16,1459511416797407640),(17,1946015222396543520),(18,2919022833594815280),(23,2919022833594815280),(24,2432519027995679400),(25,12162595139978397000),(30,183)]
private def b0wq : List (ℤ × Form) := [(88424225866718477418,AlphaDiscriminantRowTable6412.r0.form),(7721593101300068820,AlphaDiscriminantRowTable6412.r1.form),(907282927061938066,AlphaDiscriminantRowTable6412.r3.form),(906908725296026386,AlphaDiscriminantRowTable6412.r4.form),(-59353464283094577360,AlphaDiscriminantRowTable6412.r5.form),(72975570839870382000,AlphaDiscriminantRowTable6412.r6.form),(4865038055991358800,AlphaDiscriminantRowTable6412.r8.form),(5838045667189630560,AlphaDiscriminantRowTable6412.r9.form),(16541129390370619920,AlphaDiscriminantRowTable6412.r11.form),(4865038055991358800,AlphaDiscriminantRowTable6412.r12.form),(-5838045667189630560,AlphaDiscriminantRowTable6412.r13.form),(1459511416797407640,AlphaDiscriminantRowTable6412.r15.form),(1459511416797407640,AlphaDiscriminantRowTable6412.r16.form),(1946015222396543520,AlphaDiscriminantRowTable6412.r17.form),(2919022833594815280,AlphaDiscriminantRowTable6412.r18.form),(2919022833594815280,AlphaDiscriminantRowTable6412.r23.form),(2432519027995679400,AlphaDiscriminantRowTable6412.r24.form),(12162595139978397000,AlphaDiscriminantRowTable6412.r25.form),(183,AlphaDiscriminantRowTable6412.r30.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 17536565391384264935600 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
end alphaDiscriminant6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaDiscriminant

-- merged module BetaKernelAlphaDiscriminantRows
section Merged_BetaKernelAlphaDiscriminantRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant6412
open AlphaDiscriminantRowTable6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 17)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 19)) ≤ ((x 15) + ((2 : ℚ) * (x 18))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((3 : ℚ) * (x 3))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 19)) + (x 15) + ((23 : ℚ) * (x 3)) + ((-20 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((135452963 : ℚ) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-(2 : ℚ))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((140695838 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(894668905320728047120792 : ℚ)) + ((162167949260908088 : ℚ) * (x 2)) + ((440982489967405162 : ℚ) * (x 4)) + ((220483474221740296 : ℚ) * (x 5)) + ((-(166971818988835070 : ℚ)) * (x 6)) + ((423029410150 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(894662139479549780448992 : ℚ)) + ((162167935268978936 : ℚ) * (x 2)) + ((440983051299254646 : ℚ) * (x 4)) + ((220484054578246922 : ℚ) * (x 5)) + ((-(166943122606248200 : ℚ)) * (x 6)) + ((1022409196480 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1789337809877180816991458 : ℚ)) + ((324335898383282224 : ℚ) * (x 2)) + ((881964979558098078 : ℚ) * (x 4)) + ((440966948255131288 : ℚ) * (x 5)) + ((-(333943637835033766 : ℚ)) * (x 6)) + ((846058820300 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1789324278194824283647858 : ℚ)) + ((324335870399423920 : ℚ) * (x 2)) + ((881966102221797046 : ℚ) * (x 4)) + ((440968108968144540 : ℚ) * (x 5)) + ((-(333886245069860026 : ℚ)) * (x 6)) + ((2044818392960 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaDiscriminant6412.Holds x 30 := by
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
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate26 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate27 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate28 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate30 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant6412.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant6412.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant6412.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaDiscriminant6412.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant6412

end Merged_BetaKernelAlphaDiscriminantRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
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
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant6412
