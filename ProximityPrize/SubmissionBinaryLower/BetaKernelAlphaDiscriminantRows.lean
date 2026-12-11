import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaDiscriminant
section Merged_BetaKernelAlphaDiscriminant
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaDiscriminantRowTable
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
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 4 z z) z)) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .le⟩
def r17 : Row := ⟨(n 524288 (n 0 (n (-3) z z) z) (n 0 z (n 0 (n (-1) z z) (n (-1) z z)))), .le⟩
def r18 : Row := ⟨(n 5242880 (n 0 (n (-23) (n 0 (n (-1) z z) z) (n (-5) (n (-2) z z) z)) (n 0 (n 0 (n (-4) z z) z) (n 5 z z))) (n 0 z (n 20 (n (-5) z z) z))), .le⟩
def r19 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r27 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r28 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r29 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r30 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end AlphaDiscriminantRowTable
namespace alphaDiscriminant
open AlphaDiscriminantRowTable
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
private def b0w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(10,400),(11,400),(14,160),(15,40),(16,40),(18,80),(19,3),(20,400)]
private def b0wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(400,AlphaDiscriminantRowTable.r10.form),(400,AlphaDiscriminantRowTable.r11.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(400,AlphaDiscriminantRowTable.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 244841607 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(10,400),(11,400),(14,160),(15,40),(16,40),(18,80),(19,3),(20,400)]
private def b1wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(400,AlphaDiscriminantRowTable.r10.form),(400,AlphaDiscriminantRowTable.r11.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(400,AlphaDiscriminantRowTable.r20.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 244841607 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(10,400),(11,400),(14,160),(15,40),(16,40),(18,80),(19,3),(20,400)]
private def b2wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(400,AlphaDiscriminantRowTable.r10.form),(400,AlphaDiscriminantRowTable.r11.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(400,AlphaDiscriminantRowTable.r20.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 244841607 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(10,400),(11,400),(14,160),(15,40),(16,40),(18,80),(19,3),(20,400)]
private def b3wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(400,AlphaDiscriminantRowTable.r10.form),(400,AlphaDiscriminantRowTable.r11.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(400,AlphaDiscriminantRowTable.r20.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 244841607 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(11,500),(12,100),(14,160),(15,40),(16,40),(18,80),(19,3),(21,100),(25,300)]
private def b4wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(500,AlphaDiscriminantRowTable.r11.form),(100,AlphaDiscriminantRowTable.r12.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(100,AlphaDiscriminantRowTable.r21.form),(300,AlphaDiscriminantRowTable.r25.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 244841407 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(2,29200),(4,1200),(6,-1200),(7,1520),(8,160),(9,160),(11,500),(12,100),(14,160),(15,40),(16,40),(18,80),(19,3),(21,100),(25,300)]
private def b5wq : List (ℤ × Form) := [(29200,AlphaDiscriminantRowTable.r2.form),(1200,AlphaDiscriminantRowTable.r4.form),(-1200,AlphaDiscriminantRowTable.r6.form),(1520,AlphaDiscriminantRowTable.r7.form),(160,AlphaDiscriminantRowTable.r8.form),(160,AlphaDiscriminantRowTable.r9.form),(500,AlphaDiscriminantRowTable.r11.form),(100,AlphaDiscriminantRowTable.r12.form),(160,AlphaDiscriminantRowTable.r14.form),(40,AlphaDiscriminantRowTable.r15.form),(40,AlphaDiscriminantRowTable.r16.form),(80,AlphaDiscriminantRowTable.r18.form),(3,AlphaDiscriminantRowTable.r19.form),(100,AlphaDiscriminantRowTable.r21.form),(300,AlphaDiscriminantRowTable.r25.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 244841407 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(2,456400),(4,18800),(6,-18800),(7,24400),(8,2000),(11,6800),(12,3200),(13,-2400),(15,600),(16,600),(17,800),(18,1200),(19,47),(22,2400),(24,1000),(25,5000)]
private def b6wq : List (ℤ × Form) := [(456400,AlphaDiscriminantRowTable.r2.form),(18800,AlphaDiscriminantRowTable.r4.form),(-18800,AlphaDiscriminantRowTable.r6.form),(24400,AlphaDiscriminantRowTable.r7.form),(2000,AlphaDiscriminantRowTable.r8.form),(6800,AlphaDiscriminantRowTable.r11.form),(3200,AlphaDiscriminantRowTable.r12.form),(-2400,AlphaDiscriminantRowTable.r13.form),(600,AlphaDiscriminantRowTable.r15.form),(600,AlphaDiscriminantRowTable.r16.form),(800,AlphaDiscriminantRowTable.r17.form),(1200,AlphaDiscriminantRowTable.r18.form),(47,AlphaDiscriminantRowTable.r19.form),(2400,AlphaDiscriminantRowTable.r22.form),(1000,AlphaDiscriminantRowTable.r24.form),(5000,AlphaDiscriminantRowTable.r25.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 3721368803 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(2,456400),(4,18800),(6,-18800),(7,24400),(8,2000),(9,2400),(11,6800),(12,2000),(13,-2400),(15,600),(16,600),(17,800),(18,1200),(19,47),(23,1200),(24,1000),(25,5000)]
private def b7wq : List (ℤ × Form) := [(456400,AlphaDiscriminantRowTable.r2.form),(18800,AlphaDiscriminantRowTable.r4.form),(-18800,AlphaDiscriminantRowTable.r6.form),(24400,AlphaDiscriminantRowTable.r7.form),(2000,AlphaDiscriminantRowTable.r8.form),(2400,AlphaDiscriminantRowTable.r9.form),(6800,AlphaDiscriminantRowTable.r11.form),(2000,AlphaDiscriminantRowTable.r12.form),(-2400,AlphaDiscriminantRowTable.r13.form),(600,AlphaDiscriminantRowTable.r15.form),(600,AlphaDiscriminantRowTable.r16.form),(800,AlphaDiscriminantRowTable.r17.form),(1200,AlphaDiscriminantRowTable.r18.form),(47,AlphaDiscriminantRowTable.r19.form),(1200,AlphaDiscriminantRowTable.r23.form),(1000,AlphaDiscriminantRowTable.r24.form),(5000,AlphaDiscriminantRowTable.r25.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 3721368803 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(2,145960),(4,6000),(5,15),(6,-6000),(7,7577),(8,796),(9,796),(10,1990),(11,1990),(14,796),(15,199),(16,199),(18,398),(20,1990),(26,15)]
private def b8wq : List (ℤ × Form) := [(145960,AlphaDiscriminantRowTable.r2.form),(6000,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-6000,AlphaDiscriminantRowTable.r6.form),(7577,AlphaDiscriminantRowTable.r7.form),(796,AlphaDiscriminantRowTable.r8.form),(796,AlphaDiscriminantRowTable.r9.form),(1990,AlphaDiscriminantRowTable.r10.form),(1990,AlphaDiscriminantRowTable.r11.form),(796,AlphaDiscriminantRowTable.r14.form),(199,AlphaDiscriminantRowTable.r15.form),(199,AlphaDiscriminantRowTable.r16.form),(398,AlphaDiscriminantRowTable.r18.form),(1990,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 1223691606 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(2,145960),(4,6000),(5,15),(6,-6000),(7,7577),(8,796),(9,796),(10,1990),(11,1990),(14,796),(15,199),(16,199),(18,398),(20,1990),(26,15)]
private def b9wq : List (ℤ × Form) := [(145960,AlphaDiscriminantRowTable.r2.form),(6000,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-6000,AlphaDiscriminantRowTable.r6.form),(7577,AlphaDiscriminantRowTable.r7.form),(796,AlphaDiscriminantRowTable.r8.form),(796,AlphaDiscriminantRowTable.r9.form),(1990,AlphaDiscriminantRowTable.r10.form),(1990,AlphaDiscriminantRowTable.r11.form),(796,AlphaDiscriminantRowTable.r14.form),(199,AlphaDiscriminantRowTable.r15.form),(199,AlphaDiscriminantRowTable.r16.form),(398,AlphaDiscriminantRowTable.r18.form),(1990,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 1223691606 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(2,145960),(4,6000),(5,15),(6,-6000),(7,7577),(8,796),(9,796),(10,1990),(11,1990),(14,796),(15,199),(16,199),(18,398),(20,1990),(26,15)]
private def b10wq : List (ℤ × Form) := [(145960,AlphaDiscriminantRowTable.r2.form),(6000,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-6000,AlphaDiscriminantRowTable.r6.form),(7577,AlphaDiscriminantRowTable.r7.form),(796,AlphaDiscriminantRowTable.r8.form),(796,AlphaDiscriminantRowTable.r9.form),(1990,AlphaDiscriminantRowTable.r10.form),(1990,AlphaDiscriminantRowTable.r11.form),(796,AlphaDiscriminantRowTable.r14.form),(199,AlphaDiscriminantRowTable.r15.form),(199,AlphaDiscriminantRowTable.r16.form),(398,AlphaDiscriminantRowTable.r18.form),(1990,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 1223691606 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(2,145960),(4,6000),(5,15),(6,-6000),(7,7577),(8,796),(9,796),(10,1990),(11,1990),(14,796),(15,199),(16,199),(18,398),(20,1990),(26,15)]
private def b11wq : List (ℤ × Form) := [(145960,AlphaDiscriminantRowTable.r2.form),(6000,AlphaDiscriminantRowTable.r4.form),(15,AlphaDiscriminantRowTable.r5.form),(-6000,AlphaDiscriminantRowTable.r6.form),(7577,AlphaDiscriminantRowTable.r7.form),(796,AlphaDiscriminantRowTable.r8.form),(796,AlphaDiscriminantRowTable.r9.form),(1990,AlphaDiscriminantRowTable.r10.form),(1990,AlphaDiscriminantRowTable.r11.form),(796,AlphaDiscriminantRowTable.r14.form),(199,AlphaDiscriminantRowTable.r15.form),(199,AlphaDiscriminantRowTable.r16.form),(398,AlphaDiscriminantRowTable.r18.form),(1990,AlphaDiscriminantRowTable.r20.form),(15,AlphaDiscriminantRowTable.r26.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 1223691606 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(2,291920),(4,12000),(5,30),(6,-12000),(7,15154),(8,1592),(9,1592),(11,4975),(12,995),(14,1592),(15,398),(16,398),(18,796),(21,995),(25,2985),(26,30)]
private def b12wq : List (ℤ × Form) := [(291920,AlphaDiscriminantRowTable.r2.form),(12000,AlphaDiscriminantRowTable.r4.form),(30,AlphaDiscriminantRowTable.r5.form),(-12000,AlphaDiscriminantRowTable.r6.form),(15154,AlphaDiscriminantRowTable.r7.form),(1592,AlphaDiscriminantRowTable.r8.form),(1592,AlphaDiscriminantRowTable.r9.form),(4975,AlphaDiscriminantRowTable.r11.form),(995,AlphaDiscriminantRowTable.r12.form),(1592,AlphaDiscriminantRowTable.r14.form),(398,AlphaDiscriminantRowTable.r15.form),(398,AlphaDiscriminantRowTable.r16.form),(796,AlphaDiscriminantRowTable.r18.form),(995,AlphaDiscriminantRowTable.r21.form),(2985,AlphaDiscriminantRowTable.r25.form),(30,AlphaDiscriminantRowTable.r26.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 2447381222 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(2,291920),(4,12000),(5,30),(6,-12000),(7,15154),(8,1592),(9,1592),(11,4975),(12,995),(14,1592),(15,398),(16,398),(18,796),(21,995),(25,2985),(26,30)]
private def b13wq : List (ℤ × Form) := [(291920,AlphaDiscriminantRowTable.r2.form),(12000,AlphaDiscriminantRowTable.r4.form),(30,AlphaDiscriminantRowTable.r5.form),(-12000,AlphaDiscriminantRowTable.r6.form),(15154,AlphaDiscriminantRowTable.r7.form),(1592,AlphaDiscriminantRowTable.r8.form),(1592,AlphaDiscriminantRowTable.r9.form),(4975,AlphaDiscriminantRowTable.r11.form),(995,AlphaDiscriminantRowTable.r12.form),(1592,AlphaDiscriminantRowTable.r14.form),(398,AlphaDiscriminantRowTable.r15.form),(398,AlphaDiscriminantRowTable.r16.form),(796,AlphaDiscriminantRowTable.r18.form),(995,AlphaDiscriminantRowTable.r21.form),(2985,AlphaDiscriminantRowTable.r25.form),(30,AlphaDiscriminantRowTable.r26.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 2447381222 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(2,456280),(4,18800),(5,47),(6,-18800),(7,24325),(8,1990),(11,6766),(12,3184),(13,-2388),(15,597),(16,597),(17,796),(18,1194),(22,2388),(24,995),(25,4975),(26,47)]
private def b14wq : List (ℤ × Form) := [(456280,AlphaDiscriminantRowTable.r2.form),(18800,AlphaDiscriminantRowTable.r4.form),(47,AlphaDiscriminantRowTable.r5.form),(-18800,AlphaDiscriminantRowTable.r6.form),(24325,AlphaDiscriminantRowTable.r7.form),(1990,AlphaDiscriminantRowTable.r8.form),(6766,AlphaDiscriminantRowTable.r11.form),(3184,AlphaDiscriminantRowTable.r12.form),(-2388,AlphaDiscriminantRowTable.r13.form),(597,AlphaDiscriminantRowTable.r15.form),(597,AlphaDiscriminantRowTable.r16.form),(796,AlphaDiscriminantRowTable.r17.form),(1194,AlphaDiscriminantRowTable.r18.form),(2388,AlphaDiscriminantRowTable.r22.form),(995,AlphaDiscriminantRowTable.r24.form),(4975,AlphaDiscriminantRowTable.r25.form),(47,AlphaDiscriminantRowTable.r26.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 3720323074 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(2,456280),(4,18800),(5,47),(6,-18800),(7,24325),(8,1990),(9,2388),(11,6766),(12,1990),(13,-2388),(15,597),(16,597),(17,796),(18,1194),(23,1194),(24,995),(25,4975),(26,47)]
private def b15wq : List (ℤ × Form) := [(456280,AlphaDiscriminantRowTable.r2.form),(18800,AlphaDiscriminantRowTable.r4.form),(47,AlphaDiscriminantRowTable.r5.form),(-18800,AlphaDiscriminantRowTable.r6.form),(24325,AlphaDiscriminantRowTable.r7.form),(1990,AlphaDiscriminantRowTable.r8.form),(2388,AlphaDiscriminantRowTable.r9.form),(6766,AlphaDiscriminantRowTable.r11.form),(1990,AlphaDiscriminantRowTable.r12.form),(-2388,AlphaDiscriminantRowTable.r13.form),(597,AlphaDiscriminantRowTable.r15.form),(597,AlphaDiscriminantRowTable.r16.form),(796,AlphaDiscriminantRowTable.r17.form),(1194,AlphaDiscriminantRowTable.r18.form),(1194,AlphaDiscriminantRowTable.r23.form),(995,AlphaDiscriminantRowTable.r24.form),(4975,AlphaDiscriminantRowTable.r25.form),(47,AlphaDiscriminantRowTable.r26.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 3720323074 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(10,600109303540375740),(11,600109303540375740),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(20,600109303540375740),(27,19)]
private def b16wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(600109303540375740,AlphaDiscriminantRowTable.r10.form),(600109303540375740,AlphaDiscriminantRowTable.r11.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(600109303540375740,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 6260463937884694250902 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(10,600109303540375740),(11,600109303540375740),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(20,600109303540375740),(27,19)]
private def b17wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(600109303540375740,AlphaDiscriminantRowTable.r10.form),(600109303540375740,AlphaDiscriminantRowTable.r11.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(600109303540375740,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 6260463937884694250902 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(10,600109303540375740),(11,600109303540375740),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(20,600109303540375740),(27,19)]
private def b18wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(600109303540375740,AlphaDiscriminantRowTable.r10.form),(600109303540375740,AlphaDiscriminantRowTable.r11.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(600109303540375740,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 6260463937884694250902 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(10,600109303540375740),(11,600109303540375740),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(20,600109303540375740),(27,19)]
private def b19wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(600109303540375740,AlphaDiscriminantRowTable.r10.form),(600109303540375740,AlphaDiscriminantRowTable.r11.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(600109303540375740,AlphaDiscriminantRowTable.r20.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 6260463937884694250902 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(11,750136629425469675),(12,150027325885093935),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(21,150027325885093935),(25,450081977655281805),(27,19)]
private def b20wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(750136629425469675,AlphaDiscriminantRowTable.r11.form),(150027325885093935,AlphaDiscriminantRowTable.r12.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(150027325885093935,AlphaDiscriminantRowTable.r21.form),(450081977655281805,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 6260163883232924063032 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(0,3476023825316911320),(1,357625691681760120),(2,228439379451978636),(3,3892955284600),(5,-2280415353453427812),(6,2760502796285728404),(8,240043721416150296),(9,240043721416150296),(11,750136629425469675),(12,150027325885093935),(14,240043721416150296),(15,60010930354037574),(16,60010930354037574),(18,120021860708075148),(21,150027325885093935),(25,450081977655281805),(27,19)]
private def b21wq : List (ℤ × Form) := [(3476023825316911320,AlphaDiscriminantRowTable.r0.form),(357625691681760120,AlphaDiscriminantRowTable.r1.form),(228439379451978636,AlphaDiscriminantRowTable.r2.form),(3892955284600,AlphaDiscriminantRowTable.r3.form),(-2280415353453427812,AlphaDiscriminantRowTable.r5.form),(2760502796285728404,AlphaDiscriminantRowTable.r6.form),(240043721416150296,AlphaDiscriminantRowTable.r8.form),(240043721416150296,AlphaDiscriminantRowTable.r9.form),(750136629425469675,AlphaDiscriminantRowTable.r11.form),(150027325885093935,AlphaDiscriminantRowTable.r12.form),(240043721416150296,AlphaDiscriminantRowTable.r14.form),(60010930354037574,AlphaDiscriminantRowTable.r15.form),(60010930354037574,AlphaDiscriminantRowTable.r16.form),(120021860708075148,AlphaDiscriminantRowTable.r18.form),(150027325885093935,AlphaDiscriminantRowTable.r21.form),(450081977655281805,AlphaDiscriminantRowTable.r25.form),(19,AlphaDiscriminantRowTable.r27.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 6260163883232924063032 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(0,11020893284671259856),(1,1009194013526827056),(2,228055436311825524),(3,12498435387400),(5,-7321333503192584028),(6,9001639553105636100),(8,600109303540375740),(11,2040371632037277516),(12,960174885664601184),(13,-720131164248450888),(15,180032791062112722),(16,180032791062112722),(17,240043721416150296),(18,360065582124225444),(22,720131164248450888),(24,300054651770187870),(25,1500273258850939350),(27,61)]
private def b22wq : List (ℤ × Form) := [(11020893284671259856,AlphaDiscriminantRowTable.r0.form),(1009194013526827056,AlphaDiscriminantRowTable.r1.form),(228055436311825524,AlphaDiscriminantRowTable.r2.form),(12498435387400,AlphaDiscriminantRowTable.r3.form),(-7321333503192584028,AlphaDiscriminantRowTable.r5.form),(9001639553105636100,AlphaDiscriminantRowTable.r6.form),(600109303540375740,AlphaDiscriminantRowTable.r8.form),(2040371632037277516,AlphaDiscriminantRowTable.r11.form),(960174885664601184,AlphaDiscriminantRowTable.r12.form),(-720131164248450888,AlphaDiscriminantRowTable.r13.form),(180032791062112722,AlphaDiscriminantRowTable.r15.form),(180032791062112722,AlphaDiscriminantRowTable.r16.form),(240043721416150296,AlphaDiscriminantRowTable.r17.form),(360065582124225444,AlphaDiscriminantRowTable.r18.form),(720131164248450888,AlphaDiscriminantRowTable.r22.form),(300054651770187870,AlphaDiscriminantRowTable.r24.form),(1500273258850939350,AlphaDiscriminantRowTable.r25.form),(61,AlphaDiscriminantRowTable.r27.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 13474891324768270872334 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(0,11020893284671259856),(1,1009194013526827056),(2,228055436311825524),(3,12498435387400),(5,-7321333503192584028),(6,9001639553105636100),(8,600109303540375740),(9,720131164248450888),(11,2040371632037277516),(12,600109303540375740),(13,-720131164248450888),(15,180032791062112722),(16,180032791062112722),(17,240043721416150296),(18,360065582124225444),(23,360065582124225444),(24,300054651770187870),(25,1500273258850939350),(27,61)]
private def b23wq : List (ℤ × Form) := [(11020893284671259856,AlphaDiscriminantRowTable.r0.form),(1009194013526827056,AlphaDiscriminantRowTable.r1.form),(228055436311825524,AlphaDiscriminantRowTable.r2.form),(12498435387400,AlphaDiscriminantRowTable.r3.form),(-7321333503192584028,AlphaDiscriminantRowTable.r5.form),(9001639553105636100,AlphaDiscriminantRowTable.r6.form),(600109303540375740,AlphaDiscriminantRowTable.r8.form),(720131164248450888,AlphaDiscriminantRowTable.r9.form),(2040371632037277516,AlphaDiscriminantRowTable.r11.form),(600109303540375740,AlphaDiscriminantRowTable.r12.form),(-720131164248450888,AlphaDiscriminantRowTable.r13.form),(180032791062112722,AlphaDiscriminantRowTable.r15.form),(180032791062112722,AlphaDiscriminantRowTable.r16.form),(240043721416150296,AlphaDiscriminantRowTable.r17.form),(360065582124225444,AlphaDiscriminantRowTable.r18.form),(360065582124225444,AlphaDiscriminantRowTable.r23.form),(300054651770187870,AlphaDiscriminantRowTable.r24.form),(1500273258850939350,AlphaDiscriminantRowTable.r25.form),(61,AlphaDiscriminantRowTable.r27.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 13474891324768270872334 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b24w : Weights := [(0,6952056201093638138),(1,715260362086953338),(2,457388953844928888),(3,16813746486400),(5,-4560830393726082946),(6,5521005213457889882),(8,480087409865903468),(9,480087409865903468),(10,1200218524664758670),(11,1200218524664758670),(14,480087409865903468),(15,120021852466475867),(16,120021852466475867),(18,240043704932951734),(20,1200218524664758670),(28,38)]
private def b24wq : List (ℤ × Form) := [(6952056201093638138,AlphaDiscriminantRowTable.r0.form),(715260362086953338,AlphaDiscriminantRowTable.r1.form),(457388953844928888,AlphaDiscriminantRowTable.r2.form),(16813746486400,AlphaDiscriminantRowTable.r3.form),(-4560830393726082946,AlphaDiscriminantRowTable.r5.form),(5521005213457889882,AlphaDiscriminantRowTable.r6.form),(480087409865903468,AlphaDiscriminantRowTable.r8.form),(480087409865903468,AlphaDiscriminantRowTable.r9.form),(1200218524664758670,AlphaDiscriminantRowTable.r10.form),(1200218524664758670,AlphaDiscriminantRowTable.r11.form),(480087409865903468,AlphaDiscriminantRowTable.r14.form),(120021852466475867,AlphaDiscriminantRowTable.r15.form),(120021852466475867,AlphaDiscriminantRowTable.r16.form),(240043704932951734,AlphaDiscriminantRowTable.r18.form),(1200218524664758670,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r28.form)]
private theorem b24w_scan : scanOk active24 rows.toList 0 b24w b24wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b24w b24wq 12631266327360371414985 x hx h (by decide)
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).1
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b25w : Weights := [(0,6952056201093638138),(1,715260362086953338),(2,457388953844928888),(3,16813746486400),(5,-4560830393726082946),(6,5521005213457889882),(8,480087409865903468),(9,480087409865903468),(10,1200218524664758670),(11,1200218524664758670),(14,480087409865903468),(15,120021852466475867),(16,120021852466475867),(18,240043704932951734),(20,1200218524664758670),(28,38)]
private def b25wq : List (ℤ × Form) := [(6952056201093638138,AlphaDiscriminantRowTable.r0.form),(715260362086953338,AlphaDiscriminantRowTable.r1.form),(457388953844928888,AlphaDiscriminantRowTable.r2.form),(16813746486400,AlphaDiscriminantRowTable.r3.form),(-4560830393726082946,AlphaDiscriminantRowTable.r5.form),(5521005213457889882,AlphaDiscriminantRowTable.r6.form),(480087409865903468,AlphaDiscriminantRowTable.r8.form),(480087409865903468,AlphaDiscriminantRowTable.r9.form),(1200218524664758670,AlphaDiscriminantRowTable.r10.form),(1200218524664758670,AlphaDiscriminantRowTable.r11.form),(480087409865903468,AlphaDiscriminantRowTable.r14.form),(120021852466475867,AlphaDiscriminantRowTable.r15.form),(120021852466475867,AlphaDiscriminantRowTable.r16.form),(240043704932951734,AlphaDiscriminantRowTable.r18.form),(1200218524664758670,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r28.form)]
private theorem b25w_scan : scanOk active25 rows.toList 0 b25w b25wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b25w b25wq 12631266327360371414985 x hx h (by decide)
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).1
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b26w : Weights := [(0,6952056201093638138),(1,715260362086953338),(2,457388953844928888),(3,16813746486400),(5,-4560830393726082946),(6,5521005213457889882),(8,480087409865903468),(9,480087409865903468),(10,1200218524664758670),(11,1200218524664758670),(14,480087409865903468),(15,120021852466475867),(16,120021852466475867),(18,240043704932951734),(20,1200218524664758670),(28,38)]
private def b26wq : List (ℤ × Form) := [(6952056201093638138,AlphaDiscriminantRowTable.r0.form),(715260362086953338,AlphaDiscriminantRowTable.r1.form),(457388953844928888,AlphaDiscriminantRowTable.r2.form),(16813746486400,AlphaDiscriminantRowTable.r3.form),(-4560830393726082946,AlphaDiscriminantRowTable.r5.form),(5521005213457889882,AlphaDiscriminantRowTable.r6.form),(480087409865903468,AlphaDiscriminantRowTable.r8.form),(480087409865903468,AlphaDiscriminantRowTable.r9.form),(1200218524664758670,AlphaDiscriminantRowTable.r10.form),(1200218524664758670,AlphaDiscriminantRowTable.r11.form),(480087409865903468,AlphaDiscriminantRowTable.r14.form),(120021852466475867,AlphaDiscriminantRowTable.r15.form),(120021852466475867,AlphaDiscriminantRowTable.r16.form),(240043704932951734,AlphaDiscriminantRowTable.r18.form),(1200218524664758670,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r28.form)]
private theorem b26w_scan : scanOk active26 rows.toList 0 b26w b26wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b26w b26wq 12631266327360371414985 x hx h (by decide)
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).1
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b27w : Weights := [(0,6952056201093638138),(1,715260362086953338),(2,457388953844928888),(3,16813746486400),(5,-4560830393726082946),(6,5521005213457889882),(8,480087409865903468),(9,480087409865903468),(10,1200218524664758670),(11,1200218524664758670),(14,480087409865903468),(15,120021852466475867),(16,120021852466475867),(18,240043704932951734),(20,1200218524664758670),(28,38)]
private def b27wq : List (ℤ × Form) := [(6952056201093638138,AlphaDiscriminantRowTable.r0.form),(715260362086953338,AlphaDiscriminantRowTable.r1.form),(457388953844928888,AlphaDiscriminantRowTable.r2.form),(16813746486400,AlphaDiscriminantRowTable.r3.form),(-4560830393726082946,AlphaDiscriminantRowTable.r5.form),(5521005213457889882,AlphaDiscriminantRowTable.r6.form),(480087409865903468,AlphaDiscriminantRowTable.r8.form),(480087409865903468,AlphaDiscriminantRowTable.r9.form),(1200218524664758670,AlphaDiscriminantRowTable.r10.form),(1200218524664758670,AlphaDiscriminantRowTable.r11.form),(480087409865903468,AlphaDiscriminantRowTable.r14.form),(120021852466475867,AlphaDiscriminantRowTable.r15.form),(120021852466475867,AlphaDiscriminantRowTable.r16.form),(240043704932951734,AlphaDiscriminantRowTable.r18.form),(1200218524664758670,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r28.form)]
private theorem b27w_scan : scanOk active27 rows.toList 0 b27w b27wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b27w b27wq 12631266327360371414985 x hx h (by decide)
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).1
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b28w : Weights := [(0,13904112402187276276),(1,1430520724173906676),(2,914777907689857776),(3,33627492972800),(5,-9121660787452165892),(6,11042010426915779764),(8,960174819731806936),(9,960174819731806936),(11,3000546311661896675),(12,600109262332379335),(14,960174819731806936),(15,240043704932951734),(16,240043704932951734),(18,480087409865903468),(21,600109262332379335),(25,1800327786997138005),(28,76)]
private def b28wq : List (ℤ × Form) := [(13904112402187276276,AlphaDiscriminantRowTable.r0.form),(1430520724173906676,AlphaDiscriminantRowTable.r1.form),(914777907689857776,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660787452165892,AlphaDiscriminantRowTable.r5.form),(11042010426915779764,AlphaDiscriminantRowTable.r6.form),(960174819731806936,AlphaDiscriminantRowTable.r8.form),(960174819731806936,AlphaDiscriminantRowTable.r9.form),(3000546311661896675,AlphaDiscriminantRowTable.r11.form),(600109262332379335,AlphaDiscriminantRowTable.r12.form),(960174819731806936,AlphaDiscriminantRowTable.r14.form),(240043704932951734,AlphaDiscriminantRowTable.r15.form),(240043704932951734,AlphaDiscriminantRowTable.r16.form),(480087409865903468,AlphaDiscriminantRowTable.r18.form),(600109262332379335,AlphaDiscriminantRowTable.r21.form),(1800327786997138005,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r28.form)]
private theorem b28w_scan : scanOk active28 rows.toList 0 b28w b28wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b28w b28wq 25261332436196078071300 x hx h (by decide)
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).1
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b29w : Weights := [(0,13904112402187276276),(1,1430520724173906676),(2,914777907689857776),(3,33627492972800),(5,-9121660787452165892),(6,11042010426915779764),(8,960174819731806936),(9,960174819731806936),(11,3000546311661896675),(12,600109262332379335),(14,960174819731806936),(15,240043704932951734),(16,240043704932951734),(18,480087409865903468),(21,600109262332379335),(25,1800327786997138005),(28,76)]
private def b29wq : List (ℤ × Form) := [(13904112402187276276,AlphaDiscriminantRowTable.r0.form),(1430520724173906676,AlphaDiscriminantRowTable.r1.form),(914777907689857776,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660787452165892,AlphaDiscriminantRowTable.r5.form),(11042010426915779764,AlphaDiscriminantRowTable.r6.form),(960174819731806936,AlphaDiscriminantRowTable.r8.form),(960174819731806936,AlphaDiscriminantRowTable.r9.form),(3000546311661896675,AlphaDiscriminantRowTable.r11.form),(600109262332379335,AlphaDiscriminantRowTable.r12.form),(960174819731806936,AlphaDiscriminantRowTable.r14.form),(240043704932951734,AlphaDiscriminantRowTable.r15.form),(240043704932951734,AlphaDiscriminantRowTable.r16.form),(480087409865903468,AlphaDiscriminantRowTable.r18.form),(600109262332379335,AlphaDiscriminantRowTable.r21.form),(1800327786997138005,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r28.form)]
private theorem b29w_scan : scanOk active29 rows.toList 0 b29w b29wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b29w b29wq 25261332436196078071300 x hx h (by decide)
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).1
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b30w : Weights := [(0,22041814039904578330),(1,2018416872567327130),(2,457748936310764392),(3,53980975561600),(5,-14642666000910055774),(6,18003277869971380050),(8,1200218524664758670),(11,4080742983860179478),(12,1920349639463613872),(13,-1440262229597710404),(15,360065557399427601),(16,360065557399427601),(17,480087409865903468),(18,720131114798855202),(22,1440262229597710404),(24,600109262332379335),(25,3000546311661896675),(28,122)]
private def b30wq : List (ℤ × Form) := [(22041814039904578330,AlphaDiscriminantRowTable.r0.form),(2018416872567327130,AlphaDiscriminantRowTable.r1.form),(457748936310764392,AlphaDiscriminantRowTable.r2.form),(53980975561600,AlphaDiscriminantRowTable.r3.form),(-14642666000910055774,AlphaDiscriminantRowTable.r5.form),(18003277869971380050,AlphaDiscriminantRowTable.r6.form),(1200218524664758670,AlphaDiscriminantRowTable.r8.form),(4080742983860179478,AlphaDiscriminantRowTable.r11.form),(1920349639463613872,AlphaDiscriminantRowTable.r12.form),(-1440262229597710404,AlphaDiscriminantRowTable.r13.form),(360065557399427601,AlphaDiscriminantRowTable.r15.form),(360065557399427601,AlphaDiscriminantRowTable.r16.form),(480087409865903468,AlphaDiscriminantRowTable.r17.form),(720131114798855202,AlphaDiscriminantRowTable.r18.form),(1440262229597710404,AlphaDiscriminantRowTable.r22.form),(600109262332379335,AlphaDiscriminantRowTable.r24.form),(3000546311661896675,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r28.form)]
private theorem b30w_scan : scanOk active30 rows.toList 0 b30w b30wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b30w b30wq 27304028061787384275833 x hx h (by decide)
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).1
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b31w : Weights := [(0,22041814039904578330),(1,2018416872567327130),(2,457748936310764392),(3,53980975561600),(5,-14642666000910055774),(6,18003277869971380050),(8,1200218524664758670),(9,1440262229597710404),(11,4080742983860179478),(12,1200218524664758670),(13,-1440262229597710404),(15,360065557399427601),(16,360065557399427601),(17,480087409865903468),(18,720131114798855202),(23,720131114798855202),(24,600109262332379335),(25,3000546311661896675),(28,122)]
private def b31wq : List (ℤ × Form) := [(22041814039904578330,AlphaDiscriminantRowTable.r0.form),(2018416872567327130,AlphaDiscriminantRowTable.r1.form),(457748936310764392,AlphaDiscriminantRowTable.r2.form),(53980975561600,AlphaDiscriminantRowTable.r3.form),(-14642666000910055774,AlphaDiscriminantRowTable.r5.form),(18003277869971380050,AlphaDiscriminantRowTable.r6.form),(1200218524664758670,AlphaDiscriminantRowTable.r8.form),(1440262229597710404,AlphaDiscriminantRowTable.r9.form),(4080742983860179478,AlphaDiscriminantRowTable.r11.form),(1200218524664758670,AlphaDiscriminantRowTable.r12.form),(-1440262229597710404,AlphaDiscriminantRowTable.r13.form),(360065557399427601,AlphaDiscriminantRowTable.r15.form),(360065557399427601,AlphaDiscriminantRowTable.r16.form),(480087409865903468,AlphaDiscriminantRowTable.r17.form),(720131114798855202,AlphaDiscriminantRowTable.r18.form),(720131114798855202,AlphaDiscriminantRowTable.r23.form),(600109262332379335,AlphaDiscriminantRowTable.r24.form),(3000546311661896675,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r28.form)]
private theorem b31w_scan : scanOk active31 rows.toList 0 b31w b31wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b31w b31wq 27304028061787384275833 x hx h (by decide)
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).1
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b32w : Weights := [(0,13904095296632925846),(1,1430502766250220246),(2,913757517503304016),(3,15571821138400),(5,-9121661410773121222),(6,11042011181462199374),(8,960174885344539076),(9,960174885344539076),(10,2400437213361347690),(11,2400437213361347690),(14,960174885344539076),(15,240043721336134769),(16,240043721336134769),(18,480087442672269538),(20,2400437213361347690),(29,38)]
private def b32wq : List (ℤ × Form) := [(13904095296632925846,AlphaDiscriminantRowTable.r0.form),(1430502766250220246,AlphaDiscriminantRowTable.r1.form),(913757517503304016,AlphaDiscriminantRowTable.r2.form),(15571821138400,AlphaDiscriminantRowTable.r3.form),(-9121661410773121222,AlphaDiscriminantRowTable.r5.form),(11042011181462199374,AlphaDiscriminantRowTable.r6.form),(960174885344539076,AlphaDiscriminantRowTable.r8.form),(960174885344539076,AlphaDiscriminantRowTable.r9.form),(2400437213361347690,AlphaDiscriminantRowTable.r10.form),(2400437213361347690,AlphaDiscriminantRowTable.r11.form),(960174885344539076,AlphaDiscriminantRowTable.r14.form),(240043721336134769,AlphaDiscriminantRowTable.r15.form),(240043721336134769,AlphaDiscriminantRowTable.r16.form),(480087442672269538,AlphaDiscriminantRowTable.r18.form),(2400437213361347690,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b32w_scan : scanOk active32 rows.toList 0 b32w b32wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b32w b32wq 25041855743091177715035 x hx h (by decide)
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).1
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b33w : Weights := [(0,13904095296632925846),(1,1430502766250220246),(2,913757517503304016),(3,15571821138400),(5,-9121661410773121222),(6,11042011181462199374),(8,960174885344539076),(9,960174885344539076),(10,2400437213361347690),(11,2400437213361347690),(14,960174885344539076),(15,240043721336134769),(16,240043721336134769),(18,480087442672269538),(20,2400437213361347690),(29,38)]
private def b33wq : List (ℤ × Form) := [(13904095296632925846,AlphaDiscriminantRowTable.r0.form),(1430502766250220246,AlphaDiscriminantRowTable.r1.form),(913757517503304016,AlphaDiscriminantRowTable.r2.form),(15571821138400,AlphaDiscriminantRowTable.r3.form),(-9121661410773121222,AlphaDiscriminantRowTable.r5.form),(11042011181462199374,AlphaDiscriminantRowTable.r6.form),(960174885344539076,AlphaDiscriminantRowTable.r8.form),(960174885344539076,AlphaDiscriminantRowTable.r9.form),(2400437213361347690,AlphaDiscriminantRowTable.r10.form),(2400437213361347690,AlphaDiscriminantRowTable.r11.form),(960174885344539076,AlphaDiscriminantRowTable.r14.form),(240043721336134769,AlphaDiscriminantRowTable.r15.form),(240043721336134769,AlphaDiscriminantRowTable.r16.form),(480087442672269538,AlphaDiscriminantRowTable.r18.form),(2400437213361347690,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b33w_scan : scanOk active33 rows.toList 0 b33w b33wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b33w b33wq 25041855743091177715035 x hx h (by decide)
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).1
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b34w : Weights := [(0,13904095296632925846),(1,1430502766250220246),(2,913757517503304016),(3,15571821138400),(5,-9121661410773121222),(6,11042011181462199374),(8,960174885344539076),(9,960174885344539076),(10,2400437213361347690),(11,2400437213361347690),(14,960174885344539076),(15,240043721336134769),(16,240043721336134769),(18,480087442672269538),(20,2400437213361347690),(29,38)]
private def b34wq : List (ℤ × Form) := [(13904095296632925846,AlphaDiscriminantRowTable.r0.form),(1430502766250220246,AlphaDiscriminantRowTable.r1.form),(913757517503304016,AlphaDiscriminantRowTable.r2.form),(15571821138400,AlphaDiscriminantRowTable.r3.form),(-9121661410773121222,AlphaDiscriminantRowTable.r5.form),(11042011181462199374,AlphaDiscriminantRowTable.r6.form),(960174885344539076,AlphaDiscriminantRowTable.r8.form),(960174885344539076,AlphaDiscriminantRowTable.r9.form),(2400437213361347690,AlphaDiscriminantRowTable.r10.form),(2400437213361347690,AlphaDiscriminantRowTable.r11.form),(960174885344539076,AlphaDiscriminantRowTable.r14.form),(240043721336134769,AlphaDiscriminantRowTable.r15.form),(240043721336134769,AlphaDiscriminantRowTable.r16.form),(480087442672269538,AlphaDiscriminantRowTable.r18.form),(2400437213361347690,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b34w_scan : scanOk active34 rows.toList 0 b34w b34wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b34w b34wq 25041855743091177715035 x hx h (by decide)
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).1
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b35w : Weights := [(0,13904095296632925846),(1,1430502766250220246),(2,913757517503304016),(3,15571821138400),(5,-9121661410773121222),(6,11042011181462199374),(8,960174885344539076),(9,960174885344539076),(10,2400437213361347690),(11,2400437213361347690),(14,960174885344539076),(15,240043721336134769),(16,240043721336134769),(18,480087442672269538),(20,2400437213361347690),(29,38)]
private def b35wq : List (ℤ × Form) := [(13904095296632925846,AlphaDiscriminantRowTable.r0.form),(1430502766250220246,AlphaDiscriminantRowTable.r1.form),(913757517503304016,AlphaDiscriminantRowTable.r2.form),(15571821138400,AlphaDiscriminantRowTable.r3.form),(-9121661410773121222,AlphaDiscriminantRowTable.r5.form),(11042011181462199374,AlphaDiscriminantRowTable.r6.form),(960174885344539076,AlphaDiscriminantRowTable.r8.form),(960174885344539076,AlphaDiscriminantRowTable.r9.form),(2400437213361347690,AlphaDiscriminantRowTable.r10.form),(2400437213361347690,AlphaDiscriminantRowTable.r11.form),(960174885344539076,AlphaDiscriminantRowTable.r14.form),(240043721336134769,AlphaDiscriminantRowTable.r15.form),(240043721336134769,AlphaDiscriminantRowTable.r16.form),(480087442672269538,AlphaDiscriminantRowTable.r18.form),(2400437213361347690,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r29.form)]
private theorem b35w_scan : scanOk active35 rows.toList 0 b35w b35wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b35w b35wq 25041855743091177715035 x hx h (by decide)
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).1
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b36w : Weights := [(0,27808190593265851692),(1,2861005532500440492),(2,1827515035006608032),(3,31143642276800),(5,-18243322821546242444),(6,22084022362924398748),(8,1920349770689078152),(9,1920349770689078152),(11,6001093033403369225),(12,1200218606680673845),(14,1920349770689078152),(15,480087442672269538),(16,480087442672269538),(18,960174885344539076),(21,1200218606680673845),(25,3600655820042021535),(29,76)]
private def b36wq : List (ℤ × Form) := [(27808190593265851692,AlphaDiscriminantRowTable.r0.form),(2861005532500440492,AlphaDiscriminantRowTable.r1.form),(1827515035006608032,AlphaDiscriminantRowTable.r2.form),(31143642276800,AlphaDiscriminantRowTable.r3.form),(-18243322821546242444,AlphaDiscriminantRowTable.r5.form),(22084022362924398748,AlphaDiscriminantRowTable.r6.form),(1920349770689078152,AlphaDiscriminantRowTable.r8.form),(1920349770689078152,AlphaDiscriminantRowTable.r9.form),(6001093033403369225,AlphaDiscriminantRowTable.r11.form),(1200218606680673845,AlphaDiscriminantRowTable.r12.form),(1920349770689078152,AlphaDiscriminantRowTable.r14.form),(480087442672269538,AlphaDiscriminantRowTable.r15.form),(480087442672269538,AlphaDiscriminantRowTable.r16.form),(960174885344539076,AlphaDiscriminantRowTable.r18.form),(1200218606680673845,AlphaDiscriminantRowTable.r21.form),(3600655820042021535,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r29.form)]
private theorem b36w_scan : scanOk active36 rows.toList 0 b36w b36wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b36w b36wq 50081311048968994082380 x hx h (by decide)
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).1
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b37w : Weights := [(0,27808190593265851692),(1,2861005532500440492),(2,1827515035006608032),(3,31143642276800),(5,-18243322821546242444),(6,22084022362924398748),(8,1920349770689078152),(9,1920349770689078152),(11,6001093033403369225),(12,1200218606680673845),(14,1920349770689078152),(15,480087442672269538),(16,480087442672269538),(18,960174885344539076),(21,1200218606680673845),(25,3600655820042021535),(29,76)]
private def b37wq : List (ℤ × Form) := [(27808190593265851692,AlphaDiscriminantRowTable.r0.form),(2861005532500440492,AlphaDiscriminantRowTable.r1.form),(1827515035006608032,AlphaDiscriminantRowTable.r2.form),(31143642276800,AlphaDiscriminantRowTable.r3.form),(-18243322821546242444,AlphaDiscriminantRowTable.r5.form),(22084022362924398748,AlphaDiscriminantRowTable.r6.form),(1920349770689078152,AlphaDiscriminantRowTable.r8.form),(1920349770689078152,AlphaDiscriminantRowTable.r9.form),(6001093033403369225,AlphaDiscriminantRowTable.r11.form),(1200218606680673845,AlphaDiscriminantRowTable.r12.form),(1920349770689078152,AlphaDiscriminantRowTable.r14.form),(480087442672269538,AlphaDiscriminantRowTable.r15.form),(480087442672269538,AlphaDiscriminantRowTable.r16.form),(960174885344539076,AlphaDiscriminantRowTable.r18.form),(1200218606680673845,AlphaDiscriminantRowTable.r21.form),(3600655820042021535,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r29.form)]
private theorem b37w_scan : scanOk active37 rows.toList 0 b37w b37wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b37w b37wq 50081311048968994082380 x hx h (by decide)
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).1
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b38w : Weights := [(0,44083573123990449830),(1,4036776052761763430),(2,912221744943156944),(3,49993741549600),(5,-29285334003008441818),(6,36006558200420215350),(8,2400437213361347690),(11,8161486525428582146),(12,3840699541378156304),(13,-2880524656033617228),(15,720131164008404307),(16,720131164008404307),(17,960174885344539076),(18,1440262328016808614),(22,2880524656033617228),(24,1200218606680673845),(25,6001093033403369225),(29,122)]
private def b38wq : List (ℤ × Form) := [(44083573123990449830,AlphaDiscriminantRowTable.r0.form),(4036776052761763430,AlphaDiscriminantRowTable.r1.form),(912221744943156944,AlphaDiscriminantRowTable.r2.form),(49993741549600,AlphaDiscriminantRowTable.r3.form),(-29285334003008441818,AlphaDiscriminantRowTable.r5.form),(36006558200420215350,AlphaDiscriminantRowTable.r6.form),(2400437213361347690,AlphaDiscriminantRowTable.r8.form),(8161486525428582146,AlphaDiscriminantRowTable.r11.form),(3840699541378156304,AlphaDiscriminantRowTable.r12.form),(-2880524656033617228,AlphaDiscriminantRowTable.r13.form),(720131164008404307,AlphaDiscriminantRowTable.r15.form),(720131164008404307,AlphaDiscriminantRowTable.r16.form),(960174885344539076,AlphaDiscriminantRowTable.r17.form),(1440262328016808614,AlphaDiscriminantRowTable.r18.form),(2880524656033617228,AlphaDiscriminantRowTable.r22.form),(1200218606680673845,AlphaDiscriminantRowTable.r24.form),(6001093033403369225,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r29.form)]
private theorem b38w_scan : scanOk active38 rows.toList 0 b38w b38wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b38w b38wq 53899565280784606085291 x hx h (by decide)
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).1
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b39w : Weights := [(0,44083573123990449830),(1,4036776052761763430),(2,912221744943156944),(3,49993741549600),(5,-29285334003008441818),(6,36006558200420215350),(8,2400437213361347690),(9,2880524656033617228),(11,8161486525428582146),(12,2400437213361347690),(13,-2880524656033617228),(15,720131164008404307),(16,720131164008404307),(17,960174885344539076),(18,1440262328016808614),(23,1440262328016808614),(24,1200218606680673845),(25,6001093033403369225),(29,122)]
private def b39wq : List (ℤ × Form) := [(44083573123990449830,AlphaDiscriminantRowTable.r0.form),(4036776052761763430,AlphaDiscriminantRowTable.r1.form),(912221744943156944,AlphaDiscriminantRowTable.r2.form),(49993741549600,AlphaDiscriminantRowTable.r3.form),(-29285334003008441818,AlphaDiscriminantRowTable.r5.form),(36006558200420215350,AlphaDiscriminantRowTable.r6.form),(2400437213361347690,AlphaDiscriminantRowTable.r8.form),(2880524656033617228,AlphaDiscriminantRowTable.r9.form),(8161486525428582146,AlphaDiscriminantRowTable.r11.form),(2400437213361347690,AlphaDiscriminantRowTable.r12.form),(-2880524656033617228,AlphaDiscriminantRowTable.r13.form),(720131164008404307,AlphaDiscriminantRowTable.r15.form),(720131164008404307,AlphaDiscriminantRowTable.r16.form),(960174885344539076,AlphaDiscriminantRowTable.r17.form),(1440262328016808614,AlphaDiscriminantRowTable.r18.form),(1440262328016808614,AlphaDiscriminantRowTable.r23.form),(1200218606680673845,AlphaDiscriminantRowTable.r24.form),(6001093033403369225,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r29.form)]
private theorem b39w_scan : scanOk active39 rows.toList 0 b39w b39wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b39w b39wq 53899565280784606085291 x hx h (by decide)
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).1
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b40w : Weights := [(0,13904112397552556842),(1,1430520723697086442),(2,914777907385247248),(3,33627492972800),(5,-9121660784411575866),(6,11042010423235065522),(8,960174819411744828),(9,960174819411744828),(10,2400437048529362070),(11,2400437048529362070),(14,960174819411744828),(15,240043704852936207),(16,240043704852936207),(18,480087409705872414),(20,2400437048529362070),(30,38)]
private def b40wq : List (ℤ × Form) := [(13904112397552556842,AlphaDiscriminantRowTable.r0.form),(1430520723697086442,AlphaDiscriminantRowTable.r1.form),(914777907385247248,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660784411575866,AlphaDiscriminantRowTable.r5.form),(11042010423235065522,AlphaDiscriminantRowTable.r6.form),(960174819411744828,AlphaDiscriminantRowTable.r8.form),(960174819411744828,AlphaDiscriminantRowTable.r9.form),(2400437048529362070,AlphaDiscriminantRowTable.r10.form),(2400437048529362070,AlphaDiscriminantRowTable.r11.form),(960174819411744828,AlphaDiscriminantRowTable.r14.form),(240043704852936207,AlphaDiscriminantRowTable.r15.form),(240043704852936207,AlphaDiscriminantRowTable.r16.form),(480087409705872414,AlphaDiscriminantRowTable.r18.form),(2400437048529362070,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b40w_scan : scanOk active40 rows.toList 0 b40w b40wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b40w b40wq 25262532646273143541397 x hx h (by decide)
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).1
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b41w : Weights := [(0,13904112397552556842),(1,1430520723697086442),(2,914777907385247248),(3,33627492972800),(5,-9121660784411575866),(6,11042010423235065522),(8,960174819411744828),(9,960174819411744828),(10,2400437048529362070),(11,2400437048529362070),(14,960174819411744828),(15,240043704852936207),(16,240043704852936207),(18,480087409705872414),(20,2400437048529362070),(30,38)]
private def b41wq : List (ℤ × Form) := [(13904112397552556842,AlphaDiscriminantRowTable.r0.form),(1430520723697086442,AlphaDiscriminantRowTable.r1.form),(914777907385247248,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660784411575866,AlphaDiscriminantRowTable.r5.form),(11042010423235065522,AlphaDiscriminantRowTable.r6.form),(960174819411744828,AlphaDiscriminantRowTable.r8.form),(960174819411744828,AlphaDiscriminantRowTable.r9.form),(2400437048529362070,AlphaDiscriminantRowTable.r10.form),(2400437048529362070,AlphaDiscriminantRowTable.r11.form),(960174819411744828,AlphaDiscriminantRowTable.r14.form),(240043704852936207,AlphaDiscriminantRowTable.r15.form),(240043704852936207,AlphaDiscriminantRowTable.r16.form),(480087409705872414,AlphaDiscriminantRowTable.r18.form),(2400437048529362070,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b41w_scan : scanOk active41 rows.toList 0 b41w b41wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b41w b41wq 25262532646273143541397 x hx h (by decide)
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).1
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b42w : Weights := [(0,13904112397552556842),(1,1430520723697086442),(2,914777907385247248),(3,33627492972800),(5,-9121660784411575866),(6,11042010423235065522),(8,960174819411744828),(9,960174819411744828),(10,2400437048529362070),(11,2400437048529362070),(14,960174819411744828),(15,240043704852936207),(16,240043704852936207),(18,480087409705872414),(20,2400437048529362070),(30,38)]
private def b42wq : List (ℤ × Form) := [(13904112397552556842,AlphaDiscriminantRowTable.r0.form),(1430520723697086442,AlphaDiscriminantRowTable.r1.form),(914777907385247248,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660784411575866,AlphaDiscriminantRowTable.r5.form),(11042010423235065522,AlphaDiscriminantRowTable.r6.form),(960174819411744828,AlphaDiscriminantRowTable.r8.form),(960174819411744828,AlphaDiscriminantRowTable.r9.form),(2400437048529362070,AlphaDiscriminantRowTable.r10.form),(2400437048529362070,AlphaDiscriminantRowTable.r11.form),(960174819411744828,AlphaDiscriminantRowTable.r14.form),(240043704852936207,AlphaDiscriminantRowTable.r15.form),(240043704852936207,AlphaDiscriminantRowTable.r16.form),(480087409705872414,AlphaDiscriminantRowTable.r18.form),(2400437048529362070,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b42w_scan : scanOk active42 rows.toList 0 b42w b42wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b42w b42wq 25262532646273143541397 x hx h (by decide)
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).1
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b43w : Weights := [(0,13904112397552556842),(1,1430520723697086442),(2,914777907385247248),(3,33627492972800),(5,-9121660784411575866),(6,11042010423235065522),(8,960174819411744828),(9,960174819411744828),(10,2400437048529362070),(11,2400437048529362070),(14,960174819411744828),(15,240043704852936207),(16,240043704852936207),(18,480087409705872414),(20,2400437048529362070),(30,38)]
private def b43wq : List (ℤ × Form) := [(13904112397552556842,AlphaDiscriminantRowTable.r0.form),(1430520723697086442,AlphaDiscriminantRowTable.r1.form),(914777907385247248,AlphaDiscriminantRowTable.r2.form),(33627492972800,AlphaDiscriminantRowTable.r3.form),(-9121660784411575866,AlphaDiscriminantRowTable.r5.form),(11042010423235065522,AlphaDiscriminantRowTable.r6.form),(960174819411744828,AlphaDiscriminantRowTable.r8.form),(960174819411744828,AlphaDiscriminantRowTable.r9.form),(2400437048529362070,AlphaDiscriminantRowTable.r10.form),(2400437048529362070,AlphaDiscriminantRowTable.r11.form),(960174819411744828,AlphaDiscriminantRowTable.r14.form),(240043704852936207,AlphaDiscriminantRowTable.r15.form),(240043704852936207,AlphaDiscriminantRowTable.r16.form),(480087409705872414,AlphaDiscriminantRowTable.r18.form),(2400437048529362070,AlphaDiscriminantRowTable.r20.form),(38,AlphaDiscriminantRowTable.r30.form)]
private theorem b43w_scan : scanOk active43 rows.toList 0 b43w b43wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b43w b43wq 25262532646273143541397 x hx h (by decide)
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).1
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b44w : Weights := [(0,27808224795105113684),(1,2861041447394172884),(2,1829555814770494496),(3,67254985945600),(5,-18243321568823151732),(6,22084020846470131044),(8,1920349638823489656),(9,1920349638823489656),(11,6001092621323405175),(12,1200218524264681035),(14,1920349638823489656),(15,480087409705872414),(16,480087409705872414),(18,960174819411744828),(21,1200218524264681035),(25,3600655572794043105),(30,76)]
private def b44wq : List (ℤ × Form) := [(27808224795105113684,AlphaDiscriminantRowTable.r0.form),(2861041447394172884,AlphaDiscriminantRowTable.r1.form),(1829555814770494496,AlphaDiscriminantRowTable.r2.form),(67254985945600,AlphaDiscriminantRowTable.r3.form),(-18243321568823151732,AlphaDiscriminantRowTable.r5.form),(22084020846470131044,AlphaDiscriminantRowTable.r6.form),(1920349638823489656,AlphaDiscriminantRowTable.r8.form),(1920349638823489656,AlphaDiscriminantRowTable.r9.form),(6001092621323405175,AlphaDiscriminantRowTable.r11.form),(1200218524264681035,AlphaDiscriminantRowTable.r12.form),(1920349638823489656,AlphaDiscriminantRowTable.r14.form),(480087409705872414,AlphaDiscriminantRowTable.r15.form),(480087409705872414,AlphaDiscriminantRowTable.r16.form),(960174819411744828,AlphaDiscriminantRowTable.r18.form),(1200218524264681035,AlphaDiscriminantRowTable.r21.form),(3600655572794043105,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r30.form)]
private theorem b44w_scan : scanOk active44 rows.toList 0 b44w b44wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b44w b44wq 50522664855497757720724 x hx h (by decide)
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).1
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b45w : Weights := [(0,27808224795105113684),(1,2861041447394172884),(2,1829555814770494496),(3,67254985945600),(5,-18243321568823151732),(6,22084020846470131044),(8,1920349638823489656),(9,1920349638823489656),(11,6001092621323405175),(12,1200218524264681035),(14,1920349638823489656),(15,480087409705872414),(16,480087409705872414),(18,960174819411744828),(21,1200218524264681035),(25,3600655572794043105),(30,76)]
private def b45wq : List (ℤ × Form) := [(27808224795105113684,AlphaDiscriminantRowTable.r0.form),(2861041447394172884,AlphaDiscriminantRowTable.r1.form),(1829555814770494496,AlphaDiscriminantRowTable.r2.form),(67254985945600,AlphaDiscriminantRowTable.r3.form),(-18243321568823151732,AlphaDiscriminantRowTable.r5.form),(22084020846470131044,AlphaDiscriminantRowTable.r6.form),(1920349638823489656,AlphaDiscriminantRowTable.r8.form),(1920349638823489656,AlphaDiscriminantRowTable.r9.form),(6001092621323405175,AlphaDiscriminantRowTable.r11.form),(1200218524264681035,AlphaDiscriminantRowTable.r12.form),(1920349638823489656,AlphaDiscriminantRowTable.r14.form),(480087409705872414,AlphaDiscriminantRowTable.r15.form),(480087409705872414,AlphaDiscriminantRowTable.r16.form),(960174819411744828,AlphaDiscriminantRowTable.r18.form),(1200218524264681035,AlphaDiscriminantRowTable.r21.form),(3600655572794043105,AlphaDiscriminantRowTable.r25.form),(76,AlphaDiscriminantRowTable.r30.form)]
private theorem b45w_scan : scanOk active45 rows.toList 0 b45w b45wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b45w b45wq 50522664855497757720724 x hx h (by decide)
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).1
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b46w : Weights := [(0,44083628065114567066),(1,4036833743789109466),(2,915497872317383632),(3,107961951123200),(5,-29285331992058217254),(6,36006555727940431050),(8,2400437048529362070),(11,8161485964999831038),(12,3840699277646979312),(13,-2880524458235234484),(15,720131114558808621),(16,720131114558808621),(17,960174819411744828),(18,1440262229117617242),(22,2880524458235234484),(24,1200218524264681035),(25,6001092621323405175),(30,122)]
private def b46wq : List (ℤ × Form) := [(44083628065114567066,AlphaDiscriminantRowTable.r0.form),(4036833743789109466,AlphaDiscriminantRowTable.r1.form),(915497872317383632,AlphaDiscriminantRowTable.r2.form),(107961951123200,AlphaDiscriminantRowTable.r3.form),(-29285331992058217254,AlphaDiscriminantRowTable.r5.form),(36006555727940431050,AlphaDiscriminantRowTable.r6.form),(2400437048529362070,AlphaDiscriminantRowTable.r8.form),(8161485964999831038,AlphaDiscriminantRowTable.r11.form),(3840699277646979312,AlphaDiscriminantRowTable.r12.form),(-2880524458235234484,AlphaDiscriminantRowTable.r13.form),(720131114558808621,AlphaDiscriminantRowTable.r15.form),(720131114558808621,AlphaDiscriminantRowTable.r16.form),(960174819411744828,AlphaDiscriminantRowTable.r17.form),(1440262229117617242,AlphaDiscriminantRowTable.r18.form),(2880524458235234484,AlphaDiscriminantRowTable.r22.form),(1200218524264681035,AlphaDiscriminantRowTable.r24.form),(6001092621323405175,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r30.form)]
private theorem b46w_scan : scanOk active46 rows.toList 0 b46w b46wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b46w b46wq 54608056105286291147621 x hx h (by decide)
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).1
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b47w : Weights := [(0,44083628065114567066),(1,4036833743789109466),(2,915497872317383632),(3,107961951123200),(5,-29285331992058217254),(6,36006555727940431050),(8,2400437048529362070),(9,2880524458235234484),(11,8161485964999831038),(12,2400437048529362070),(13,-2880524458235234484),(15,720131114558808621),(16,720131114558808621),(17,960174819411744828),(18,1440262229117617242),(23,1440262229117617242),(24,1200218524264681035),(25,6001092621323405175),(30,122)]
private def b47wq : List (ℤ × Form) := [(44083628065114567066,AlphaDiscriminantRowTable.r0.form),(4036833743789109466,AlphaDiscriminantRowTable.r1.form),(915497872317383632,AlphaDiscriminantRowTable.r2.form),(107961951123200,AlphaDiscriminantRowTable.r3.form),(-29285331992058217254,AlphaDiscriminantRowTable.r5.form),(36006555727940431050,AlphaDiscriminantRowTable.r6.form),(2400437048529362070,AlphaDiscriminantRowTable.r8.form),(2880524458235234484,AlphaDiscriminantRowTable.r9.form),(8161485964999831038,AlphaDiscriminantRowTable.r11.form),(2400437048529362070,AlphaDiscriminantRowTable.r12.form),(-2880524458235234484,AlphaDiscriminantRowTable.r13.form),(720131114558808621,AlphaDiscriminantRowTable.r15.form),(720131114558808621,AlphaDiscriminantRowTable.r16.form),(960174819411744828,AlphaDiscriminantRowTable.r17.form),(1440262229117617242,AlphaDiscriminantRowTable.r18.form),(1440262229117617242,AlphaDiscriminantRowTable.r23.form),(1200218524264681035,AlphaDiscriminantRowTable.r24.form),(6001092621323405175,AlphaDiscriminantRowTable.r25.form),(122,AlphaDiscriminantRowTable.r30.form)]
private theorem b47w_scan : scanOk active47 rows.toList 0 b47w b47wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b47w b47wq 54608056105286291147621 x hx h (by decide)
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).1
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).2
    (by decide +kernel)
end case47
end alphaDiscriminant
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaDiscriminant

-- merged module BetaKernelAlphaDiscriminantRows
section Merged_BetaKernelAlphaDiscriminantRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant
open AlphaDiscriminantRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaDiscriminant.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaDiscriminant.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaDiscriminant.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaDiscriminant.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaDiscriminant.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaDiscriminant.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaDiscriminant.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaDiscriminant.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaDiscriminant.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaDiscriminant.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaDiscriminant.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaDiscriminant.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaDiscriminant.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaDiscriminant.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 17)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaDiscriminant.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaDiscriminant.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 19)) ≤ ((x 15) + ((2 : ℚ) * (x 18))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaDiscriminant.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((3 : ℚ) * (x 3))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaDiscriminant.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 19)) + (x 15) + ((23 : ℚ) * (x 3)) + ((-20 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaDiscriminant.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaDiscriminant.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaDiscriminant.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaDiscriminant.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-(2 : ℚ))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaDiscriminant.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaDiscriminant.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaDiscriminant.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaDiscriminant.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminant.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminant.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminant.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminant.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaDiscriminant.Holds x 30 := by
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
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate26 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate27 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate27 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate28 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate28 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate28 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate28 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate28 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate29 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate29 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate30 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate30 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate30 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate30 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate30 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaDiscriminant.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant

end Merged_BetaKernelAlphaDiscriminantRows
