import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaSmallPower
section Merged_BetaKernelAlphaSmallPower
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaSmallPowerRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r8 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r9 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r13 : Row := ⟨(n 1572864 (n 0 (n (-9) z z) z) (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-3) z z) (n (-3) z z)))), .le⟩
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 2 z z) z)) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 4194304 (n 0 (n (-20) (n 0 (n (-1) z z) z) (n (-4) (n (-2) z z) z)) (n 0 z (n 4 z z))) (n 0 z (n 16 (n (-4) z z) z))), .le⟩
def r16 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r17 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r18 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r19 : Row := ⟨(n 4 (n (-1) (n 0 z (n 0 (n 2 z z) z)) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) (n 0 z (n 0 (n 4 z z) z)) (n 0 (n (-2) z z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r22 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r23 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r24 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r25 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r26 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r27 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end AlphaSmallPowerRowTable
namespace alphaSmallPower
open AlphaSmallPowerRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 16) || [16,17,18,19].contains i
def active1 (i : ℕ) : Bool := (i < 16) || [16,17,18,20].contains i
def active2 (i : ℕ) : Bool := (i < 16) || [16,17,19,21].contains i
def active3 (i : ℕ) : Bool := (i < 16) || [16,17,20,21].contains i
def active4 (i : ℕ) : Bool := (i < 16) || [16,18,19,22].contains i
def active5 (i : ℕ) : Bool := (i < 16) || [16,18,20,22].contains i
def active6 (i : ℕ) : Bool := (i < 16) || [16,19,21,22].contains i
def active7 (i : ℕ) : Bool := (i < 16) || [16,20,21,22].contains i
def active8 (i : ℕ) : Bool := (i < 16) || [17,18,19,23].contains i
def active9 (i : ℕ) : Bool := (i < 16) || [17,18,20,23].contains i
def active10 (i : ℕ) : Bool := (i < 16) || [17,19,21,23].contains i
def active11 (i : ℕ) : Bool := (i < 16) || [17,20,21,23].contains i
def active12 (i : ℕ) : Bool := (i < 16) || [18,19,22,23].contains i
def active13 (i : ℕ) : Bool := (i < 16) || [18,20,22,23].contains i
def active14 (i : ℕ) : Bool := (i < 16) || [19,21,22,23].contains i
def active15 (i : ℕ) : Bool := (i < 16) || [20,21,22,23].contains i
def active16 (i : ℕ) : Bool := (i < 16) || [17,18,19,24].contains i
def active17 (i : ℕ) : Bool := (i < 16) || [17,18,20,24].contains i
def active18 (i : ℕ) : Bool := (i < 16) || [17,19,21,24].contains i
def active19 (i : ℕ) : Bool := (i < 16) || [17,20,21,24].contains i
def active20 (i : ℕ) : Bool := (i < 16) || [18,19,22,24].contains i
def active21 (i : ℕ) : Bool := (i < 16) || [18,20,22,24].contains i
def active22 (i : ℕ) : Bool := (i < 16) || [19,21,22,24].contains i
def active23 (i : ℕ) : Bool := (i < 16) || [20,21,22,24].contains i
def active24 (i : ℕ) : Bool := (i < 16) || [17,18,19,25].contains i
def active25 (i : ℕ) : Bool := (i < 16) || [17,18,20,25].contains i
def active26 (i : ℕ) : Bool := (i < 16) || [17,19,21,25].contains i
def active27 (i : ℕ) : Bool := (i < 16) || [17,20,21,25].contains i
def active28 (i : ℕ) : Bool := (i < 16) || [18,19,22,25].contains i
def active29 (i : ℕ) : Bool := (i < 16) || [18,20,22,25].contains i
def active30 (i : ℕ) : Bool := (i < 16) || [19,21,22,25].contains i
def active31 (i : ℕ) : Bool := (i < 16) || [20,21,22,25].contains i
def active32 (i : ℕ) : Bool := (i < 16) || [17,18,19,26].contains i
def active33 (i : ℕ) : Bool := (i < 16) || [17,18,20,26].contains i
def active34 (i : ℕ) : Bool := (i < 16) || [17,19,21,26].contains i
def active35 (i : ℕ) : Bool := (i < 16) || [17,20,21,26].contains i
def active36 (i : ℕ) : Bool := (i < 16) || [18,19,22,26].contains i
def active37 (i : ℕ) : Bool := (i < 16) || [18,20,22,26].contains i
def active38 (i : ℕ) : Bool := (i < 16) || [19,21,22,26].contains i
def active39 (i : ℕ) : Bool := (i < 16) || [20,21,22,26].contains i
def active40 (i : ℕ) : Bool := (i < 16) || [17,18,19,27].contains i
def active41 (i : ℕ) : Bool := (i < 16) || [17,18,20,27].contains i
def active42 (i : ℕ) : Bool := (i < 16) || [17,19,21,27].contains i
def active43 (i : ℕ) : Bool := (i < 16) || [17,20,21,27].contains i
def active44 (i : ℕ) : Bool := (i < 16) || [18,19,22,27].contains i
def active45 (i : ℕ) : Bool := (i < 16) || [18,20,22,27].contains i
def active46 (i : ℕ) : Bool := (i < 16) || [19,21,22,27].contains i
def active47 (i : ℕ) : Bool := (i < 16) || [20,21,22,27].contains i
def active (branch : Fin 48) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47] branch
def Satisfies (branch : Fin 48) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 16
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(9,200),(10,200),(14,50),(15,50),(16,1),(17,200)]
private def b0wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(200,AlphaSmallPowerRowTable.r9.form),(200,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(200,AlphaSmallPowerRowTable.r17.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 67718599 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(9,200),(10,200),(14,50),(15,50),(16,1),(17,200)]
private def b1wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(200,AlphaSmallPowerRowTable.r9.form),(200,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(200,AlphaSmallPowerRowTable.r17.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 67718599 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(9,200),(10,200),(14,50),(15,50),(16,1),(17,200)]
private def b2wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(200,AlphaSmallPowerRowTable.r9.form),(200,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(200,AlphaSmallPowerRowTable.r17.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 67718599 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(9,200),(10,200),(14,50),(15,50),(16,1),(17,200)]
private def b3wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(200,AlphaSmallPowerRowTable.r9.form),(200,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(200,AlphaSmallPowerRowTable.r17.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 67718599 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(10,250),(11,50),(14,50),(15,50),(16,1),(18,50),(22,150)]
private def b4wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(250,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r11.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(50,AlphaSmallPowerRowTable.r18.form),(150,AlphaSmallPowerRowTable.r22.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 67718499 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(1,10000),(3,400),(5,-400),(6,700),(7,50),(8,50),(10,250),(11,50),(14,50),(15,50),(16,1),(18,50),(22,150)]
private def b5wq : List (ℤ × Form) := [(10000,AlphaSmallPowerRowTable.r1.form),(400,AlphaSmallPowerRowTable.r3.form),(-400,AlphaSmallPowerRowTable.r5.form),(700,AlphaSmallPowerRowTable.r6.form),(50,AlphaSmallPowerRowTable.r7.form),(50,AlphaSmallPowerRowTable.r8.form),(250,AlphaSmallPowerRowTable.r10.form),(50,AlphaSmallPowerRowTable.r11.form),(50,AlphaSmallPowerRowTable.r14.form),(50,AlphaSmallPowerRowTable.r15.form),(1,AlphaSmallPowerRowTable.r16.form),(50,AlphaSmallPowerRowTable.r18.form),(150,AlphaSmallPowerRowTable.r22.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 67718499 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(1,226000),(3,9200),(5,-9200),(6,15400),(7,700),(10,4800),(11,2100),(12,-900),(13,400),(15,900),(16,23),(19,900),(21,150),(22,3450)]
private def b6wq : List (ℤ × Form) := [(226000,AlphaSmallPowerRowTable.r1.form),(9200,AlphaSmallPowerRowTable.r3.form),(-9200,AlphaSmallPowerRowTable.r5.form),(15400,AlphaSmallPowerRowTable.r6.form),(700,AlphaSmallPowerRowTable.r7.form),(4800,AlphaSmallPowerRowTable.r10.form),(2100,AlphaSmallPowerRowTable.r11.form),(-900,AlphaSmallPowerRowTable.r12.form),(400,AlphaSmallPowerRowTable.r13.form),(900,AlphaSmallPowerRowTable.r15.form),(23,AlphaSmallPowerRowTable.r16.form),(900,AlphaSmallPowerRowTable.r19.form),(150,AlphaSmallPowerRowTable.r21.form),(3450,AlphaSmallPowerRowTable.r22.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 1441510427 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(1,226000),(3,9200),(5,-9200),(6,15400),(7,700),(8,900),(10,4800),(11,1650),(12,-900),(13,400),(15,900),(16,23),(20,450),(21,150),(22,3450)]
private def b7wq : List (ℤ × Form) := [(226000,AlphaSmallPowerRowTable.r1.form),(9200,AlphaSmallPowerRowTable.r3.form),(-9200,AlphaSmallPowerRowTable.r5.form),(15400,AlphaSmallPowerRowTable.r6.form),(700,AlphaSmallPowerRowTable.r7.form),(900,AlphaSmallPowerRowTable.r8.form),(4800,AlphaSmallPowerRowTable.r10.form),(1650,AlphaSmallPowerRowTable.r11.form),(-900,AlphaSmallPowerRowTable.r12.form),(400,AlphaSmallPowerRowTable.r13.form),(900,AlphaSmallPowerRowTable.r15.form),(23,AlphaSmallPowerRowTable.r16.form),(450,AlphaSmallPowerRowTable.r20.form),(150,AlphaSmallPowerRowTable.r21.form),(3450,AlphaSmallPowerRowTable.r22.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 1441510427 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(9,796),(10,796),(14,199),(15,199),(17,796),(23,4)]
private def b8wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(796,AlphaSmallPowerRowTable.r9.form),(796,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(796,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 271014587 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(9,796),(10,796),(14,199),(15,199),(17,796),(23,4)]
private def b9wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(796,AlphaSmallPowerRowTable.r9.form),(796,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(796,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 271014587 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(9,796),(10,796),(14,199),(15,199),(17,796),(23,4)]
private def b10wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(796,AlphaSmallPowerRowTable.r9.form),(796,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(796,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 271014587 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(9,796),(10,796),(14,199),(15,199),(17,796),(23,4)]
private def b11wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(796,AlphaSmallPowerRowTable.r9.form),(796,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(796,AlphaSmallPowerRowTable.r17.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 271014587 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(10,995),(11,199),(14,199),(15,199),(18,199),(22,597),(23,4)]
private def b12wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(995,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r11.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(199,AlphaSmallPowerRowTable.r18.form),(597,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 271014189 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(1,39984),(3,1600),(4,4),(5,-1600),(6,2790),(7,199),(8,199),(10,995),(11,199),(14,199),(15,199),(18,199),(22,597),(23,4)]
private def b13wq : List (ℤ × Form) := [(39984,AlphaSmallPowerRowTable.r1.form),(1600,AlphaSmallPowerRowTable.r3.form),(4,AlphaSmallPowerRowTable.r4.form),(-1600,AlphaSmallPowerRowTable.r5.form),(2790,AlphaSmallPowerRowTable.r6.form),(199,AlphaSmallPowerRowTable.r7.form),(199,AlphaSmallPowerRowTable.r8.form),(995,AlphaSmallPowerRowTable.r10.form),(199,AlphaSmallPowerRowTable.r11.form),(199,AlphaSmallPowerRowTable.r14.form),(199,AlphaSmallPowerRowTable.r15.form),(199,AlphaSmallPowerRowTable.r18.form),(597,AlphaSmallPowerRowTable.r22.form),(4,AlphaSmallPowerRowTable.r23.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 271014189 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(1,903712),(3,36800),(4,92),(5,-36800),(6,61384),(7,2786),(10,19104),(11,8358),(12,-3582),(13,1592),(15,3582),(19,3582),(21,597),(22,13731),(23,92)]
private def b14wq : List (ℤ × Form) := [(903712,AlphaSmallPowerRowTable.r1.form),(36800,AlphaSmallPowerRowTable.r3.form),(92,AlphaSmallPowerRowTable.r4.form),(-36800,AlphaSmallPowerRowTable.r5.form),(61384,AlphaSmallPowerRowTable.r6.form),(2786,AlphaSmallPowerRowTable.r7.form),(19104,AlphaSmallPowerRowTable.r10.form),(8358,AlphaSmallPowerRowTable.r11.form),(-3582,AlphaSmallPowerRowTable.r12.form),(1592,AlphaSmallPowerRowTable.r13.form),(3582,AlphaSmallPowerRowTable.r15.form),(3582,AlphaSmallPowerRowTable.r19.form),(597,AlphaSmallPowerRowTable.r21.form),(13731,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r23.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 5771586448 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(1,903712),(3,36800),(4,92),(5,-36800),(6,61384),(7,2786),(8,3582),(10,19104),(11,6567),(12,-3582),(13,1592),(15,3582),(20,1791),(21,597),(22,13731),(23,92)]
private def b15wq : List (ℤ × Form) := [(903712,AlphaSmallPowerRowTable.r1.form),(36800,AlphaSmallPowerRowTable.r3.form),(92,AlphaSmallPowerRowTable.r4.form),(-36800,AlphaSmallPowerRowTable.r5.form),(61384,AlphaSmallPowerRowTable.r6.form),(2786,AlphaSmallPowerRowTable.r7.form),(3582,AlphaSmallPowerRowTable.r8.form),(19104,AlphaSmallPowerRowTable.r10.form),(6567,AlphaSmallPowerRowTable.r11.form),(-3582,AlphaSmallPowerRowTable.r12.form),(1592,AlphaSmallPowerRowTable.r13.form),(3582,AlphaSmallPowerRowTable.r15.form),(1791,AlphaSmallPowerRowTable.r20.form),(597,AlphaSmallPowerRowTable.r21.form),(13731,AlphaSmallPowerRowTable.r22.form),(92,AlphaSmallPowerRowTable.r23.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 5771586448 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(9,75931695733650900),(10,75931695733650900),(14,18982923933412725),(15,18982923933412725),(17,75931695733650900),(24,2)]
private def b16wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(75931695733650900,AlphaSmallPowerRowTable.r9.form),(75931695733650900,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(75931695733650900,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 2894119104693101692133 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(9,75931695733650900),(10,75931695733650900),(14,18982923933412725),(15,18982923933412725),(17,75931695733650900),(24,2)]
private def b17wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(75931695733650900,AlphaSmallPowerRowTable.r9.form),(75931695733650900,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(75931695733650900,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 2894119104693101692133 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(9,75931695733650900),(10,75931695733650900),(14,18982923933412725),(15,18982923933412725),(17,75931695733650900),(24,2)]
private def b18wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(75931695733650900,AlphaSmallPowerRowTable.r9.form),(75931695733650900,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(75931695733650900,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 2894119104693101692133 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(9,75931695733650900),(10,75931695733650900),(14,18982923933412725),(15,18982923933412725),(17,75931695733650900),(24,2)]
private def b19wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(75931695733650900,AlphaSmallPowerRowTable.r9.form),(75931695733650900,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(75931695733650900,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 2894119104693101692133 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(10,94914619667063625),(11,18982923933412725),(14,18982923933412725),(15,18982923933412725),(18,18982923933412725),(22,56948771800238175),(24,2)]
private def b20wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(94914619667063625,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r11.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(18982923933412725,AlphaSmallPowerRowTable.r18.form),(56948771800238175,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 2894081138845234866683 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(0,328252435119489600),(1,75095431912548408),(2,409784766800),(4,-240043721416150296),(5,328224051364998792),(6,25717213651627854),(7,18982923933412725),(8,18982923933412725),(10,94914619667063625),(11,18982923933412725),(14,18982923933412725),(15,18982923933412725),(18,18982923933412725),(22,56948771800238175),(24,2)]
private def b21wq : List (ℤ × Form) := [(328252435119489600,AlphaSmallPowerRowTable.r0.form),(75095431912548408,AlphaSmallPowerRowTable.r1.form),(409784766800,AlphaSmallPowerRowTable.r2.form),(-240043721416150296,AlphaSmallPowerRowTable.r4.form),(328224051364998792,AlphaSmallPowerRowTable.r5.form),(25717213651627854,AlphaSmallPowerRowTable.r6.form),(18982923933412725,AlphaSmallPowerRowTable.r7.form),(18982923933412725,AlphaSmallPowerRowTable.r8.form),(94914619667063625,AlphaSmallPowerRowTable.r10.form),(18982923933412725,AlphaSmallPowerRowTable.r11.form),(18982923933412725,AlphaSmallPowerRowTable.r14.form),(18982923933412725,AlphaSmallPowerRowTable.r15.form),(18982923933412725,AlphaSmallPowerRowTable.r18.form),(56948771800238175,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r24.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 2894081138845234866683 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(0,7549806007748260800),(1,208561019315595384),(2,9425049636400),(4,-5521005592571456808),(5,7549153181394972216),(6,325734978919662492),(7,265760935067778150),(10,1822360697607621600),(11,797282805203334450),(12,-341692630801429050),(13,151863391467301800),(15,341692630801429050),(19,341692630801429050),(21,56948771800238175),(22,1309821751405478025),(24,46)]
private def b22wq : List (ℤ × Form) := [(7549806007748260800,AlphaSmallPowerRowTable.r0.form),(208561019315595384,AlphaSmallPowerRowTable.r1.form),(9425049636400,AlphaSmallPowerRowTable.r2.form),(-5521005592571456808,AlphaSmallPowerRowTable.r4.form),(7549153181394972216,AlphaSmallPowerRowTable.r5.form),(325734978919662492,AlphaSmallPowerRowTable.r6.form),(265760935067778150,AlphaSmallPowerRowTable.r7.form),(1822360697607621600,AlphaSmallPowerRowTable.r10.form),(797282805203334450,AlphaSmallPowerRowTable.r11.form),(-341692630801429050,AlphaSmallPowerRowTable.r12.form),(151863391467301800,AlphaSmallPowerRowTable.r13.form),(341692630801429050,AlphaSmallPowerRowTable.r15.form),(341692630801429050,AlphaSmallPowerRowTable.r19.form),(56948771800238175,AlphaSmallPowerRowTable.r21.form),(1309821751405478025,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r24.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 22517768807818922703484 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(0,7549806007748260800),(1,208561019315595384),(2,9425049636400),(4,-5521005592571456808),(5,7549153181394972216),(6,325734978919662492),(7,265760935067778150),(8,341692630801429050),(10,1822360697607621600),(11,626436489802619925),(12,-341692630801429050),(13,151863391467301800),(15,341692630801429050),(20,170846315400714525),(21,56948771800238175),(22,1309821751405478025),(24,46)]
private def b23wq : List (ℤ × Form) := [(7549806007748260800,AlphaSmallPowerRowTable.r0.form),(208561019315595384,AlphaSmallPowerRowTable.r1.form),(9425049636400,AlphaSmallPowerRowTable.r2.form),(-5521005592571456808,AlphaSmallPowerRowTable.r4.form),(7549153181394972216,AlphaSmallPowerRowTable.r5.form),(325734978919662492,AlphaSmallPowerRowTable.r6.form),(265760935067778150,AlphaSmallPowerRowTable.r7.form),(341692630801429050,AlphaSmallPowerRowTable.r8.form),(1822360697607621600,AlphaSmallPowerRowTable.r10.form),(626436489802619925,AlphaSmallPowerRowTable.r11.form),(-341692630801429050,AlphaSmallPowerRowTable.r12.form),(151863391467301800,AlphaSmallPowerRowTable.r13.form),(341692630801429050,AlphaSmallPowerRowTable.r15.form),(170846315400714525,AlphaSmallPowerRowTable.r20.form),(56948771800238175,AlphaSmallPowerRowTable.r21.form),(1309821751405478025,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r24.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 22517768807818922703484 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b24w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(9,37965726472464772),(10,37965726472464772),(14,9491431618116193),(15,9491431618116193),(17,37965726472464772),(25,1)]
private def b24wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(37965726472464772,AlphaSmallPowerRowTable.r9.form),(37965726472464772,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(37965726472464772,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b24w_scan : scanOk active24 rows.toList 0 b24w b24wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b24w b24wq 1450018770909087393122 x hx h (by decide)
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).1
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b25w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(9,37965726472464772),(10,37965726472464772),(14,9491431618116193),(15,9491431618116193),(17,37965726472464772),(25,1)]
private def b25wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(37965726472464772,AlphaSmallPowerRowTable.r9.form),(37965726472464772,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(37965726472464772,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b25w_scan : scanOk active25 rows.toList 0 b25w b25wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b25w b25wq 1450018770909087393122 x hx h (by decide)
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).1
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b26w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(9,37965726472464772),(10,37965726472464772),(14,9491431618116193),(15,9491431618116193),(17,37965726472464772),(25,1)]
private def b26wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(37965726472464772,AlphaSmallPowerRowTable.r9.form),(37965726472464772,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(37965726472464772,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b26w_scan : scanOk active26 rows.toList 0 b26w b26wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b26w b26wq 1450018770909087393122 x hx h (by decide)
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).1
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b27w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(9,37965726472464772),(10,37965726472464772),(14,9491431618116193),(15,9491431618116193),(17,37965726472464772),(25,1)]
private def b27wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(37965726472464772,AlphaSmallPowerRowTable.r9.form),(37965726472464772,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(37965726472464772,AlphaSmallPowerRowTable.r17.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b27w_scan : scanOk active27 rows.toList 0 b27w b27wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b27w b27wq 1450018770909087393122 x hx h (by decide)
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).1
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b28w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(10,47457158090580965),(11,9491431618116193),(14,9491431618116193),(15,9491431618116193),(18,9491431618116193),(22,28474294854348579),(25,1)]
private def b28wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(47457158090580965,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r11.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(9491431618116193,AlphaSmallPowerRowTable.r18.form),(28474294854348579,AlphaSmallPowerRowTable.r22.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b28w_scan : scanOk active28 rows.toList 0 b28w b28wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b28w b28wq 1449999788045851160736 x hx h (by decide)
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).1
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b29w : Weights := [(0,164126206289649600),(1,37560665236856304),(2,442467012800),(4,-120021852466475867),(5,164112251988022190),(6,12858190187150835),(7,9491431618116193),(8,9491431618116193),(10,47457158090580965),(11,9491431618116193),(14,9491431618116193),(15,9491431618116193),(18,9491431618116193),(22,28474294854348579),(25,1)]
private def b29wq : List (ℤ × Form) := [(164126206289649600,AlphaSmallPowerRowTable.r0.form),(37560665236856304,AlphaSmallPowerRowTable.r1.form),(442467012800,AlphaSmallPowerRowTable.r2.form),(-120021852466475867,AlphaSmallPowerRowTable.r4.form),(164112251988022190,AlphaSmallPowerRowTable.r5.form),(12858190187150835,AlphaSmallPowerRowTable.r6.form),(9491431618116193,AlphaSmallPowerRowTable.r7.form),(9491431618116193,AlphaSmallPowerRowTable.r8.form),(47457158090580965,AlphaSmallPowerRowTable.r10.form),(9491431618116193,AlphaSmallPowerRowTable.r11.form),(9491431618116193,AlphaSmallPowerRowTable.r14.form),(9491431618116193,AlphaSmallPowerRowTable.r15.form),(9491431618116193,AlphaSmallPowerRowTable.r18.form),(28474294854348579,AlphaSmallPowerRowTable.r22.form),(1,AlphaSmallPowerRowTable.r25.form)]
private theorem b29w_scan : scanOk active29 rows.toList 0 b29w b29wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b29w b29wq 1449999788045851160736 x hx h (by decide)
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).1
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b30w : Weights := [(0,3774902744661940800),(1,104580770998399552),(2,10176741294400),(4,-2760502606728944941),(5,3774581795724510370),(6,162858331650842503),(7,132880042653626702),(10,911177435339154528),(11,398640127960880106),(12,-170845769126091474),(13,75931452944929544),(15,170845769126091474),(19,170845769126091474),(21,28474294854348579),(22,654908781650017317),(25,23)]
private def b30wq : List (ℤ × Form) := [(3774902744661940800,AlphaSmallPowerRowTable.r0.form),(104580770998399552,AlphaSmallPowerRowTable.r1.form),(10176741294400,AlphaSmallPowerRowTable.r2.form),(-2760502606728944941,AlphaSmallPowerRowTable.r4.form),(3774581795724510370,AlphaSmallPowerRowTable.r5.form),(162858331650842503,AlphaSmallPowerRowTable.r6.form),(132880042653626702,AlphaSmallPowerRowTable.r7.form),(911177435339154528,AlphaSmallPowerRowTable.r10.form),(398640127960880106,AlphaSmallPowerRowTable.r11.form),(-170845769126091474,AlphaSmallPowerRowTable.r12.form),(75931452944929544,AlphaSmallPowerRowTable.r13.form),(170845769126091474,AlphaSmallPowerRowTable.r15.form),(170845769126091474,AlphaSmallPowerRowTable.r19.form),(28474294854348579,AlphaSmallPowerRowTable.r21.form),(654908781650017317,AlphaSmallPowerRowTable.r22.form),(23,AlphaSmallPowerRowTable.r25.form)]
private theorem b30w_scan : scanOk active30 rows.toList 0 b30w b30wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b30w b30wq 11327016850107955962835 x hx h (by decide)
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).1
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b31w : Weights := [(0,3774902744661940800),(1,104580770998399552),(2,10176741294400),(4,-2760502606728944941),(5,3774581795724510370),(6,162858331650842503),(7,132880042653626702),(8,170845769126091474),(10,911177435339154528),(11,313217243397834369),(12,-170845769126091474),(13,75931452944929544),(15,170845769126091474),(20,85422884563045737),(21,28474294854348579),(22,654908781650017317),(25,23)]
private def b31wq : List (ℤ × Form) := [(3774902744661940800,AlphaSmallPowerRowTable.r0.form),(104580770998399552,AlphaSmallPowerRowTable.r1.form),(10176741294400,AlphaSmallPowerRowTable.r2.form),(-2760502606728944941,AlphaSmallPowerRowTable.r4.form),(3774581795724510370,AlphaSmallPowerRowTable.r5.form),(162858331650842503,AlphaSmallPowerRowTable.r6.form),(132880042653626702,AlphaSmallPowerRowTable.r7.form),(170845769126091474,AlphaSmallPowerRowTable.r8.form),(911177435339154528,AlphaSmallPowerRowTable.r10.form),(313217243397834369,AlphaSmallPowerRowTable.r11.form),(-170845769126091474,AlphaSmallPowerRowTable.r12.form),(75931452944929544,AlphaSmallPowerRowTable.r13.form),(170845769126091474,AlphaSmallPowerRowTable.r15.form),(85422884563045737,AlphaSmallPowerRowTable.r20.form),(28474294854348579,AlphaSmallPowerRowTable.r21.form),(654908781650017317,AlphaSmallPowerRowTable.r22.form),(23,AlphaSmallPowerRowTable.r25.form)]
private theorem b31w_scan : scanOk active31 rows.toList 0 b31w b31wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b31w b31wq 11327016850107955962835 x hx h (by decide)
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).1
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b32w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(9,151863391416679548),(10,151863391416679548),(14,37965847854169887),(15,37965847854169887),(17,151863391416679548),(26,2)]
private def b32wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(151863391416679548,AlphaSmallPowerRowTable.r9.form),(151863391416679548,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(151863391416679548,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b32w_scan : scanOk active32 rows.toList 0 b32w b32wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b32w b32wq 5788238207451736115253 x hx h (by decide)
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).1
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b33w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(9,151863391416679548),(10,151863391416679548),(14,37965847854169887),(15,37965847854169887),(17,151863391416679548),(26,2)]
private def b33wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(151863391416679548,AlphaSmallPowerRowTable.r9.form),(151863391416679548,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(151863391416679548,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b33w_scan : scanOk active33 rows.toList 0 b33w b33wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b33w b33wq 5788238207451736115253 x hx h (by decide)
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).1
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b34w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(9,151863391416679548),(10,151863391416679548),(14,37965847854169887),(15,37965847854169887),(17,151863391416679548),(26,2)]
private def b34wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(151863391416679548,AlphaSmallPowerRowTable.r9.form),(151863391416679548,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(151863391416679548,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b34w_scan : scanOk active34 rows.toList 0 b34w b34wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b34w b34wq 5788238207451736115253 x hx h (by decide)
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).1
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b35w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(9,151863391416679548),(10,151863391416679548),(14,37965847854169887),(15,37965847854169887),(17,151863391416679548),(26,2)]
private def b35wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(151863391416679548,AlphaSmallPowerRowTable.r9.form),(151863391416679548,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(151863391416679548,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b35w_scan : scanOk active35 rows.toList 0 b35w b35wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b35w b35wq 5788238207451736115253 x hx h (by decide)
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).1
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b36w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(10,189829239270849435),(11,37965847854169887),(14,37965847854169887),(15,37965847854169887),(18,37965847854169887),(22,113897543562509661),(26,2)]
private def b36wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(189829239270849435,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r11.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(37965847854169887,AlphaSmallPowerRowTable.r18.form),(113897543562509661,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b36w_scan : scanOk active36 rows.toList 0 b36w b36wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b36w b36wq 5788162275756027775479 x hx h (by decide)
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).1
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b37w : Weights := [(0,656504870020142400),(1,150190863775029416),(2,819569533600),(4,-480087442672269538),(5,656448102511179980),(6,51434427286108880),(7,37965847854169887),(8,37965847854169887),(10,189829239270849435),(11,37965847854169887),(14,37965847854169887),(15,37965847854169887),(18,37965847854169887),(22,113897543562509661),(26,2)]
private def b37wq : List (ℤ × Form) := [(656504870020142400,AlphaSmallPowerRowTable.r0.form),(150190863775029416,AlphaSmallPowerRowTable.r1.form),(819569533600,AlphaSmallPowerRowTable.r2.form),(-480087442672269538,AlphaSmallPowerRowTable.r4.form),(656448102511179980,AlphaSmallPowerRowTable.r5.form),(51434427286108880,AlphaSmallPowerRowTable.r6.form),(37965847854169887,AlphaSmallPowerRowTable.r7.form),(37965847854169887,AlphaSmallPowerRowTable.r8.form),(189829239270849435,AlphaSmallPowerRowTable.r10.form),(37965847854169887,AlphaSmallPowerRowTable.r11.form),(37965847854169887,AlphaSmallPowerRowTable.r14.form),(37965847854169887,AlphaSmallPowerRowTable.r15.form),(37965847854169887,AlphaSmallPowerRowTable.r18.form),(113897543562509661,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r26.form)]
private theorem b37w_scan : scanOk active37 rows.toList 0 b37w b37wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b37w b37wq 5788162275756027775479 x hx h (by decide)
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).1
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b38w : Weights := [(0,15099612010463275200),(1,417122038492085608),(2,18850099272800),(4,-11042011181462199374),(5,15098306357757139540),(6,651469957622125822),(7,531521869958378418),(10,3644721394000309152),(11,1594565609875135254),(12,-683385261375057966),(13,303726782833359096),(15,683385261375057966),(19,683385261375057966),(21,113897543562509661),(22,2619643501937722203),(26,46)]
private def b38wq : List (ℤ × Form) := [(15099612010463275200,AlphaSmallPowerRowTable.r0.form),(417122038492085608,AlphaSmallPowerRowTable.r1.form),(18850099272800,AlphaSmallPowerRowTable.r2.form),(-11042011181462199374,AlphaSmallPowerRowTable.r4.form),(15098306357757139540,AlphaSmallPowerRowTable.r5.form),(651469957622125822,AlphaSmallPowerRowTable.r6.form),(531521869958378418,AlphaSmallPowerRowTable.r7.form),(3644721394000309152,AlphaSmallPowerRowTable.r10.form),(1594565609875135254,AlphaSmallPowerRowTable.r11.form),(-683385261375057966,AlphaSmallPowerRowTable.r12.form),(303726782833359096,AlphaSmallPowerRowTable.r13.form),(683385261375057966,AlphaSmallPowerRowTable.r15.form),(683385261375057966,AlphaSmallPowerRowTable.r19.form),(113897543562509661,AlphaSmallPowerRowTable.r21.form),(2619643501937722203,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r26.form)]
private theorem b38w_scan : scanOk active38 rows.toList 0 b38w b38wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b38w b38wq 45035537600510395860030 x hx h (by decide)
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).1
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b39w : Weights := [(0,15099612010463275200),(1,417122038492085608),(2,18850099272800),(4,-11042011181462199374),(5,15098306357757139540),(6,651469957622125822),(7,531521869958378418),(8,683385261375057966),(10,3644721394000309152),(11,1252872979187606271),(12,-683385261375057966),(13,303726782833359096),(15,683385261375057966),(20,341692630687528983),(21,113897543562509661),(22,2619643501937722203),(26,46)]
private def b39wq : List (ℤ × Form) := [(15099612010463275200,AlphaSmallPowerRowTable.r0.form),(417122038492085608,AlphaSmallPowerRowTable.r1.form),(18850099272800,AlphaSmallPowerRowTable.r2.form),(-11042011181462199374,AlphaSmallPowerRowTable.r4.form),(15098306357757139540,AlphaSmallPowerRowTable.r5.form),(651469957622125822,AlphaSmallPowerRowTable.r6.form),(531521869958378418,AlphaSmallPowerRowTable.r7.form),(683385261375057966,AlphaSmallPowerRowTable.r8.form),(3644721394000309152,AlphaSmallPowerRowTable.r10.form),(1252872979187606271,AlphaSmallPowerRowTable.r11.form),(-683385261375057966,AlphaSmallPowerRowTable.r12.form),(303726782833359096,AlphaSmallPowerRowTable.r13.form),(683385261375057966,AlphaSmallPowerRowTable.r15.form),(341692630687528983,AlphaSmallPowerRowTable.r20.form),(113897543562509661,AlphaSmallPowerRowTable.r21.form),(2619643501937722203,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r26.form)]
private theorem b39w_scan : scanOk active39 rows.toList 0 b39w b39wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b39w b39wq 45035537600510395860030 x hx h (by decide)
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).1
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b40w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(9,151862905839236836),(10,151862905839236836),(14,37965726459809209),(15,37965726459809209),(17,151862905839236836),(27,2)]
private def b40wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(151862905839236836,AlphaSmallPowerRowTable.r9.form),(151862905839236836,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(151862905839236836,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b40w_scan : scanOk active40 rows.toList 0 b40w b40wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b40w b40wq 5800075081701882303475 x hx h (by decide)
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).1
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b41w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(9,151862905839236836),(10,151862905839236836),(14,37965726459809209),(15,37965726459809209),(17,151862905839236836),(27,2)]
private def b41wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(151862905839236836,AlphaSmallPowerRowTable.r9.form),(151862905839236836,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(151862905839236836,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b41w_scan : scanOk active41 rows.toList 0 b41w b41wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b41w b41wq 5800075081701882303475 x hx h (by decide)
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).1
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b42w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(9,151862905839236836),(10,151862905839236836),(14,37965726459809209),(15,37965726459809209),(17,151862905839236836),(27,2)]
private def b42wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(151862905839236836,AlphaSmallPowerRowTable.r9.form),(151862905839236836,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(151862905839236836,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b42w_scan : scanOk active42 rows.toList 0 b42w b42wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b42w b42wq 5800075081701882303475 x hx h (by decide)
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).1
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b43w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(9,151862905839236836),(10,151862905839236836),(14,37965726459809209),(15,37965726459809209),(17,151862905839236836),(27,2)]
private def b43wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(151862905839236836,AlphaSmallPowerRowTable.r9.form),(151862905839236836,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(151862905839236836,AlphaSmallPowerRowTable.r17.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b43w_scan : scanOk active43 rows.toList 0 b43w b43wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b43w b43wq 5800075081701882303475 x hx h (by decide)
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).1
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b44w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(10,189828632299046045),(11,37965726459809209),(14,37965726459809209),(15,37965726459809209),(18,37965726459809209),(22,113897179379427627),(27,2)]
private def b44wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(189828632299046045,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r11.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(37965726459809209,AlphaSmallPowerRowTable.r18.form),(113897179379427627,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b44w_scan : scanOk active44 rows.toList 0 b44w b44wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b44w b44wq 5799999150248962685057 x hx h (by decide)
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).1
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b45w : Weights := [(0,656504824939761600),(1,150242660897357816),(2,1769868051200),(4,-480087409705872414),(5,656449007733271156),(6,51432760731456512),(7,37965726459809209),(8,37965726459809209),(10,189828632299046045),(11,37965726459809209),(14,37965726459809209),(15,37965726459809209),(18,37965726459809209),(22,113897179379427627),(27,2)]
private def b45wq : List (ℤ × Form) := [(656504824939761600,AlphaSmallPowerRowTable.r0.form),(150242660897357816,AlphaSmallPowerRowTable.r1.form),(1769868051200,AlphaSmallPowerRowTable.r2.form),(-480087409705872414,AlphaSmallPowerRowTable.r4.form),(656449007733271156,AlphaSmallPowerRowTable.r5.form),(51432760731456512,AlphaSmallPowerRowTable.r6.form),(37965726459809209,AlphaSmallPowerRowTable.r7.form),(37965726459809209,AlphaSmallPowerRowTable.r8.form),(189828632299046045,AlphaSmallPowerRowTable.r10.form),(37965726459809209,AlphaSmallPowerRowTable.r11.form),(37965726459809209,AlphaSmallPowerRowTable.r14.form),(37965726459809209,AlphaSmallPowerRowTable.r15.form),(37965726459809209,AlphaSmallPowerRowTable.r18.form),(113897179379427627,AlphaSmallPowerRowTable.r22.form),(2,AlphaSmallPowerRowTable.r27.form)]
private theorem b45w_scan : scanOk active45 rows.toList 0 b45w b45wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b45w b45wq 5799999150248962685057 x hx h (by decide)
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).1
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b46w : Weights := [(0,15099610973614516800),(1,418323083854493048),(2,40706965177600),(4,-11042010423235065522),(5,15098327177865236588),(6,651433326386170850),(7,531520170437328926),(10,3644709740141684064),(11,1594560511311986778),(12,-683383076276565762),(13,303725811678473672),(15,683383076276565762),(19,683383076276565762),(21,113897179379427627),(22,2619635125726835421),(27,46)]
private def b46wq : List (ℤ × Form) := [(15099610973614516800,AlphaSmallPowerRowTable.r0.form),(418323083854493048,AlphaSmallPowerRowTable.r1.form),(40706965177600,AlphaSmallPowerRowTable.r2.form),(-11042010423235065522,AlphaSmallPowerRowTable.r4.form),(15098327177865236588,AlphaSmallPowerRowTable.r5.form),(651433326386170850,AlphaSmallPowerRowTable.r6.form),(531520170437328926,AlphaSmallPowerRowTable.r7.form),(3644709740141684064,AlphaSmallPowerRowTable.r10.form),(1594560511311986778,AlphaSmallPowerRowTable.r11.form),(-683383076276565762,AlphaSmallPowerRowTable.r12.form),(303725811678473672,AlphaSmallPowerRowTable.r13.form),(683383076276565762,AlphaSmallPowerRowTable.r15.form),(683383076276565762,AlphaSmallPowerRowTable.r19.form),(113897179379427627,AlphaSmallPowerRowTable.r21.form),(2619635125726835421,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r27.form)]
private theorem b46w_scan : scanOk active46 rows.toList 0 b46w b46wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b46w b46wq 45308067385304374304402 x hx h (by decide)
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).1
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b47w : Weights := [(0,15099610973614516800),(1,418323083854493048),(2,40706965177600),(4,-11042010423235065522),(5,15098327177865236588),(6,651433326386170850),(7,531520170437328926),(8,683383076276565762),(10,3644709740141684064),(11,1252868973173703897),(12,-683383076276565762),(13,303725811678473672),(15,683383076276565762),(20,341691538138282881),(21,113897179379427627),(22,2619635125726835421),(27,46)]
private def b47wq : List (ℤ × Form) := [(15099610973614516800,AlphaSmallPowerRowTable.r0.form),(418323083854493048,AlphaSmallPowerRowTable.r1.form),(40706965177600,AlphaSmallPowerRowTable.r2.form),(-11042010423235065522,AlphaSmallPowerRowTable.r4.form),(15098327177865236588,AlphaSmallPowerRowTable.r5.form),(651433326386170850,AlphaSmallPowerRowTable.r6.form),(531520170437328926,AlphaSmallPowerRowTable.r7.form),(683383076276565762,AlphaSmallPowerRowTable.r8.form),(3644709740141684064,AlphaSmallPowerRowTable.r10.form),(1252868973173703897,AlphaSmallPowerRowTable.r11.form),(-683383076276565762,AlphaSmallPowerRowTable.r12.form),(303725811678473672,AlphaSmallPowerRowTable.r13.form),(683383076276565762,AlphaSmallPowerRowTable.r15.form),(341691538138282881,AlphaSmallPowerRowTable.r20.form),(113897179379427627,AlphaSmallPowerRowTable.r21.form),(2619635125726835421,AlphaSmallPowerRowTable.r22.form),(46,AlphaSmallPowerRowTable.r27.form)]
private theorem b47w_scan : scanOk active47 rows.toList 0 b47w b47wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b47w b47wq 45308067385304374304402 x hx h (by decide)
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).1
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).2
    (by decide +kernel)
end case47
end alphaSmallPower
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaSmallPower

-- merged module BetaKernelAlphaSmallPowerRows
section Merged_BetaKernelAlphaSmallPowerRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
open AlphaSmallPowerRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaSmallPower.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaSmallPower.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaSmallPower.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaSmallPower.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaSmallPower.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaSmallPower.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaSmallPower.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaSmallPower.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaSmallPower.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaSmallPower.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaSmallPower.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaSmallPower.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaSmallPower.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 14)) ≥ ((1572864 : ℚ) - ((3 : ℚ) * (x 10)) - (x 8) - ((9 : ℚ) * (x 3))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaSmallPower.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 19)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaSmallPower.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) ≤ (((2 : ℚ) * (x 10)) + (x 19) + ((x 15) / (2 : ℚ)) + ((10 : ℚ) * (x 3)) + ((-8 : ℚ) * (x 6))))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaSmallPower.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaSmallPower.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaSmallPower.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaSmallPower.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaSmallPower.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaSmallPower.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaSmallPower.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaSmallPower.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaSmallPower.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaSmallPower.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaSmallPower.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaSmallPower.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaSmallPower.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate16 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate17 x ∨ Predicate22 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate16 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx p
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate23 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate23 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate23 x hx p
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate23 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate23 x hx p
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate24 x hx p
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate24 x hx p
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate24 x hx p
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate24 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate24 x hx p
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate25 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate25 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate25 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate25 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate25 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate26 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate26 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate26 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate26 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate26 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate27 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate27 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate17 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate17 x hx h
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate27 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate19 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate18 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx u
  · exact predicate20 x hx v
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate19 x) : False := by
  apply BetaKernel.alphaSmallPower.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i)
    (p : Predicate27 x) (h : Predicate22 x) (u : Predicate21 x) (v : Predicate20 x) : False := by
  apply BetaKernel.alphaSmallPower.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaSmallPower.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx v
  · exact predicate21 x hx u
  · exact predicate22 x hx h
  · exact predicate27 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<16 → BetaKernel.alphaSmallPower.Holds x i := by
    suffices proof : ∀ i : Fin 16, BetaKernel.alphaSmallPower.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower

end Merged_BetaKernelAlphaSmallPowerRows
