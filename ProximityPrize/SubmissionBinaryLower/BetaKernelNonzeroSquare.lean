import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace NonzeroSquareRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r1 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r4 : Row := ⟨(n 5242874 z (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .le⟩
def r5 : Row := ⟨(n 1048561 (n 0 (n 0 z (n 0 z (n 524288 z z))) z) (n 0 (n 0 (n 0 (n 0 (n 1048576 z z) z) (n 0 (n (-524288) z z) z)) z) z)), .le⟩
def r6 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r7 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z), .le⟩
def r8 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z), .le⟩
def r9 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))), .le⟩
def r11 : Row := ⟨(n 0 z (n 0 (n 1 z z) (n 0 (n 0 (n (-2097152) z z) z) z))), .eq⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) (n 1 z z)) z), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n (-2097152) z z) z))) (n 0 z (n 1 z z))), .eq⟩
def r14 : Row := ⟨(n 0 (n 1 z z) (n 0 (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z) z)), .eq⟩
def r15 : Row := ⟨(n 5242874 (n (-1) z z) (n 1 z z)), .eq⟩
def r16 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r17 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r18 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-433453) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
def r20 : Row := ⟨(n 0 z (n (-1) (n 0 (n 1 z z) z) z)), .le⟩
def r21 : Row := ⟨(n 2 (n 0 z (n 0 (n 1 z z) z)) (n (-1) z z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2 z z) z))), .eq⟩
def r23 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-1048576) z z))) z) (n 0 z (n 0 (n 1 z z) (n 0 z (n (-2097152) z z))))), .eq⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z (n 2097152 z z))) z) (n 0 (n 0 z (n 0 z (n (-2097152) z z))) z)), .eq⟩
def r25 : Row := ⟨(n 5 (n 0 z (n 0 z (n 2 z z))) (n (-2) (n 0 z (n 1 z z)) z)), .le⟩
def r26 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n (-3145728) z z))) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) z z) (n (-2) z z)))), .eq⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 2097152 z z) z) z)) (n 0 z (n 0 (n 6291456 z z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 2097152 z z) z)) (n 0 (n 0 (n 0 (n 2097152 z z) z) z) z))), .le⟩
def r28 : Row := ⟨(n (-4194304) (n 0 (n 0 z (n 0 z (n 2097152 z z))) (n 0 (n 0 (n 1 z z) z) (n (-2) z z))) z), .eq⟩
def r29 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 2097152 (n (-4194304) z z) z) z)) (n 0 (n 0 (n (-1) (n (-2097152) z z) z) z) (n 0 (n 16777216 z z) z))) (n 0 (n 0 z (n 0 (n 8388608 z z) z)) (n 0 (n 0 (n 0 (n (-4194304) z z) z) z) z))), .le⟩
def r30 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n (-1) z z) (n (-1) z z)))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r32 : Row := ⟨(n (-1048575) (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r33 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n 184509424 (n (-1) (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r39 : Row := ⟨(n (-662049278740993773156692) (n 120021860708075148 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 0 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r40 : Row := ⟨(n (-662046329613646343741580) (n 120021852466475867 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 0 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r41 : Row := ⟨(n (-1324098557040618739821780) (n 240043721336134769 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 0 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r42 : Row := ⟨(n (-1324092658785923880991556) (n 240043704852936207 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 0 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end NonzeroSquareRowTable
namespace nonzeroSquare
open NonzeroSquareRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 33) || [33,34,35].contains i
def active1 (i : ℕ) : Bool := (i < 33) || [33,34,36].contains i
def active2 (i : ℕ) : Bool := (i < 33) || [33,35,37].contains i
def active3 (i : ℕ) : Bool := (i < 33) || [33,36,37].contains i
def active4 (i : ℕ) : Bool := (i < 33) || [34,35,38].contains i
def active5 (i : ℕ) : Bool := (i < 33) || [34,36,38].contains i
def active6 (i : ℕ) : Bool := (i < 33) || [35,37,38].contains i
def active7 (i : ℕ) : Bool := (i < 33) || [36,37,38].contains i
def active8 (i : ℕ) : Bool := (i < 33) || [34,35,39].contains i
def active9 (i : ℕ) : Bool := (i < 33) || [34,36,39].contains i
def active10 (i : ℕ) : Bool := (i < 33) || [35,37,39].contains i
def active11 (i : ℕ) : Bool := (i < 33) || [36,37,39].contains i
def active12 (i : ℕ) : Bool := (i < 33) || [34,35,40].contains i
def active13 (i : ℕ) : Bool := (i < 33) || [34,36,40].contains i
def active14 (i : ℕ) : Bool := (i < 33) || [35,37,40].contains i
def active15 (i : ℕ) : Bool := (i < 33) || [36,37,40].contains i
def active16 (i : ℕ) : Bool := (i < 33) || [34,35,41].contains i
def active17 (i : ℕ) : Bool := (i < 33) || [34,36,41].contains i
def active18 (i : ℕ) : Bool := (i < 33) || [35,37,41].contains i
def active19 (i : ℕ) : Bool := (i < 33) || [36,37,41].contains i
def active20 (i : ℕ) : Bool := (i < 33) || [34,35,42].contains i
def active21 (i : ℕ) : Bool := (i < 33) || [34,36,42].contains i
def active22 (i : ℕ) : Bool := (i < 33) || [35,37,42].contains i
def active23 (i : ℕ) : Bool := (i < 33) || [36,37,42].contains i
def active (branch : Fin 24) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23] branch
def Satisfies (branch : Fin 24) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 33
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,2638825390080000),(1,439804231680000),(5,838860000),(8,104673445727436800),(10,1759216926720000),(11,-1258290000),(12,-1258290000),(13,-48234468400),(14,-419430400),(15,-419430400),(16,-3355440800),(18,2097150800),(19,1677720400),(20,419430000),(21,419430000),(22,419430000),(23,-838860000),(25,209715000),(27,419430000),(28,209715000),(29,209715000),(31,209715000),(33,5242877),(35,419430000)]
private def b0wq : List (ℤ × Form) := [(2638825390080000,NonzeroSquareRowTable.r0.form),(439804231680000,NonzeroSquareRowTable.r1.form),(838860000,NonzeroSquareRowTable.r5.form),(104673445727436800,NonzeroSquareRowTable.r8.form),(1759216926720000,NonzeroSquareRowTable.r10.form),(-1258290000,NonzeroSquareRowTable.r11.form),(-1258290000,NonzeroSquareRowTable.r12.form),(-48234468400,NonzeroSquareRowTable.r13.form),(-419430400,NonzeroSquareRowTable.r14.form),(-419430400,NonzeroSquareRowTable.r15.form),(-3355440800,NonzeroSquareRowTable.r16.form),(2097150800,NonzeroSquareRowTable.r18.form),(1677720400,NonzeroSquareRowTable.r19.form),(419430000,NonzeroSquareRowTable.r20.form),(419430000,NonzeroSquareRowTable.r21.form),(419430000,NonzeroSquareRowTable.r22.form),(-838860000,NonzeroSquareRowTable.r23.form),(209715000,NonzeroSquareRowTable.r25.form),(419430000,NonzeroSquareRowTable.r27.form),(209715000,NonzeroSquareRowTable.r28.form),(209715000,NonzeroSquareRowTable.r29.form),(209715000,NonzeroSquareRowTable.r31.form),(5242877,NonzeroSquareRowTable.r33.form),(419430000,NonzeroSquareRowTable.r35.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 558878613029673 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(0,1258291200),(1,419430400),(2,629145600),(3,629145600),(8,21390950400),(9,104857600),(11,-600),(12,-600),(13,-9200),(16,-1000),(18,400),(19,500),(20,50),(21,50),(22,50),(23,-100),(24,-200),(25,200),(27,100),(28,200),(29,200),(32,200),(33,1),(36,100)]
private def b1wq : List (ℤ × Form) := [(1258291200,NonzeroSquareRowTable.r0.form),(419430400,NonzeroSquareRowTable.r1.form),(629145600,NonzeroSquareRowTable.r2.form),(629145600,NonzeroSquareRowTable.r3.form),(21390950400,NonzeroSquareRowTable.r8.form),(104857600,NonzeroSquareRowTable.r9.form),(-600,NonzeroSquareRowTable.r11.form),(-600,NonzeroSquareRowTable.r12.form),(-9200,NonzeroSquareRowTable.r13.form),(-1000,NonzeroSquareRowTable.r16.form),(400,NonzeroSquareRowTable.r18.form),(500,NonzeroSquareRowTable.r19.form),(50,NonzeroSquareRowTable.r20.form),(50,NonzeroSquareRowTable.r21.form),(50,NonzeroSquareRowTable.r22.form),(-100,NonzeroSquareRowTable.r23.form),(-200,NonzeroSquareRowTable.r24.form),(200,NonzeroSquareRowTable.r25.form),(100,NonzeroSquareRowTable.r27.form),(200,NonzeroSquareRowTable.r28.form),(200,NonzeroSquareRowTable.r29.form),(200,NonzeroSquareRowTable.r32.form),(1,NonzeroSquareRowTable.r33.form),(100,NonzeroSquareRowTable.r36.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 154408549 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(0,2638825390080000),(1,439804231680000),(5,838860000),(8,104673445727436800),(10,1759216926720000),(11,-1258290000),(12,-1258290000),(13,-48234468400),(14,-419430400),(15,-419430400),(16,-3355440800),(18,2097150800),(19,1677720400),(20,419430000),(21,419430000),(22,419430000),(23,-838860000),(25,209715000),(27,419430000),(28,209715000),(29,209715000),(31,209715000),(33,5242877),(35,419430000)]
private def b2wq : List (ℤ × Form) := [(2638825390080000,NonzeroSquareRowTable.r0.form),(439804231680000,NonzeroSquareRowTable.r1.form),(838860000,NonzeroSquareRowTable.r5.form),(104673445727436800,NonzeroSquareRowTable.r8.form),(1759216926720000,NonzeroSquareRowTable.r10.form),(-1258290000,NonzeroSquareRowTable.r11.form),(-1258290000,NonzeroSquareRowTable.r12.form),(-48234468400,NonzeroSquareRowTable.r13.form),(-419430400,NonzeroSquareRowTable.r14.form),(-419430400,NonzeroSquareRowTable.r15.form),(-3355440800,NonzeroSquareRowTable.r16.form),(2097150800,NonzeroSquareRowTable.r18.form),(1677720400,NonzeroSquareRowTable.r19.form),(419430000,NonzeroSquareRowTable.r20.form),(419430000,NonzeroSquareRowTable.r21.form),(419430000,NonzeroSquareRowTable.r22.form),(-838860000,NonzeroSquareRowTable.r23.form),(209715000,NonzeroSquareRowTable.r25.form),(419430000,NonzeroSquareRowTable.r27.form),(209715000,NonzeroSquareRowTable.r28.form),(209715000,NonzeroSquareRowTable.r29.form),(209715000,NonzeroSquareRowTable.r31.form),(5242877,NonzeroSquareRowTable.r33.form),(419430000,NonzeroSquareRowTable.r35.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 558878613029673 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(0,1258291200),(1,419430400),(2,629145600),(3,629145600),(8,21390950400),(9,104857600),(11,-600),(12,-600),(13,-9200),(16,-1000),(18,400),(19,500),(20,50),(21,50),(22,50),(23,-100),(24,-200),(25,200),(27,100),(28,200),(29,200),(32,200),(33,1),(36,100)]
private def b3wq : List (ℤ × Form) := [(1258291200,NonzeroSquareRowTable.r0.form),(419430400,NonzeroSquareRowTable.r1.form),(629145600,NonzeroSquareRowTable.r2.form),(629145600,NonzeroSquareRowTable.r3.form),(21390950400,NonzeroSquareRowTable.r8.form),(104857600,NonzeroSquareRowTable.r9.form),(-600,NonzeroSquareRowTable.r11.form),(-600,NonzeroSquareRowTable.r12.form),(-9200,NonzeroSquareRowTable.r13.form),(-1000,NonzeroSquareRowTable.r16.form),(400,NonzeroSquareRowTable.r18.form),(500,NonzeroSquareRowTable.r19.form),(50,NonzeroSquareRowTable.r20.form),(50,NonzeroSquareRowTable.r21.form),(50,NonzeroSquareRowTable.r22.form),(-100,NonzeroSquareRowTable.r23.form),(-200,NonzeroSquareRowTable.r24.form),(200,NonzeroSquareRowTable.r25.form),(100,NonzeroSquareRowTable.r27.form),(200,NonzeroSquareRowTable.r28.form),(200,NonzeroSquareRowTable.r29.form),(200,NonzeroSquareRowTable.r32.form),(1,NonzeroSquareRowTable.r33.form),(100,NonzeroSquareRowTable.r36.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 154408549 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(0,2625631263129600),(1,437605210521600),(5,834665700),(8,104655853558169600),(10,1750420842086400),(11,-1251998550),(12,-1251998550),(13,-48234468400),(14,-417333248),(15,-422576125),(16,-3349149350),(18,2097150800),(19,1674574675),(20,417332850),(21,417332850),(22,417332850),(23,-834665700),(25,208666425),(27,417332850),(28,208666425),(29,208666425),(31,208666425),(35,417332850),(38,5242877)]
private def b4wq : List (ℤ × Form) := [(2625631263129600,NonzeroSquareRowTable.r0.form),(437605210521600,NonzeroSquareRowTable.r1.form),(834665700,NonzeroSquareRowTable.r5.form),(104655853558169600,NonzeroSquareRowTable.r8.form),(1750420842086400,NonzeroSquareRowTable.r10.form),(-1251998550,NonzeroSquareRowTable.r11.form),(-1251998550,NonzeroSquareRowTable.r12.form),(-48234468400,NonzeroSquareRowTable.r13.form),(-417333248,NonzeroSquareRowTable.r14.form),(-422576125,NonzeroSquareRowTable.r15.form),(-3349149350,NonzeroSquareRowTable.r16.form),(2097150800,NonzeroSquareRowTable.r18.form),(1674574675,NonzeroSquareRowTable.r19.form),(417332850,NonzeroSquareRowTable.r20.form),(417332850,NonzeroSquareRowTable.r21.form),(417332850,NonzeroSquareRowTable.r22.form),(-834665700,NonzeroSquareRowTable.r23.form),(208666425,NonzeroSquareRowTable.r25.form),(417332850,NonzeroSquareRowTable.r27.form),(208666425,NonzeroSquareRowTable.r28.form),(208666425,NonzeroSquareRowTable.r29.form),(208666425,NonzeroSquareRowTable.r31.form),(417332850,NonzeroSquareRowTable.r35.form),(5242877,NonzeroSquareRowTable.r38.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 558043172432748 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(0,5007998976),(1,1669332992),(2,2503999488),(3,2503999488),(8,85521858560),(9,417333248),(11,-2388),(12,-2388),(13,-36800),(15,-4),(16,-3988),(18,1600),(19,1994),(20,199),(21,199),(22,199),(23,-398),(24,-796),(25,796),(27,398),(28,796),(29,796),(32,796),(36,398),(38,4)]
private def b5wq : List (ℤ × Form) := [(5007998976,NonzeroSquareRowTable.r0.form),(1669332992,NonzeroSquareRowTable.r1.form),(2503999488,NonzeroSquareRowTable.r2.form),(2503999488,NonzeroSquareRowTable.r3.form),(85521858560,NonzeroSquareRowTable.r8.form),(417333248,NonzeroSquareRowTable.r9.form),(-2388,NonzeroSquareRowTable.r11.form),(-2388,NonzeroSquareRowTable.r12.form),(-36800,NonzeroSquareRowTable.r13.form),(-4,NonzeroSquareRowTable.r15.form),(-3988,NonzeroSquareRowTable.r16.form),(1600,NonzeroSquareRowTable.r18.form),(1994,NonzeroSquareRowTable.r19.form),(199,NonzeroSquareRowTable.r20.form),(199,NonzeroSquareRowTable.r21.form),(199,NonzeroSquareRowTable.r22.form),(-398,NonzeroSquareRowTable.r23.form),(-796,NonzeroSquareRowTable.r24.form),(796,NonzeroSquareRowTable.r25.form),(398,NonzeroSquareRowTable.r27.form),(796,NonzeroSquareRowTable.r28.form),(796,NonzeroSquareRowTable.r29.form),(796,NonzeroSquareRowTable.r32.form),(398,NonzeroSquareRowTable.r36.form),(4,NonzeroSquareRowTable.r38.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 616040588 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(0,2625631263129600),(1,437605210521600),(5,834665700),(8,104655853558169600),(10,1750420842086400),(11,-1251998550),(12,-1251998550),(13,-48234468400),(14,-417333248),(15,-422576125),(16,-3349149350),(18,2097150800),(19,1674574675),(20,417332850),(21,417332850),(22,417332850),(23,-834665700),(25,208666425),(27,417332850),(28,208666425),(29,208666425),(31,208666425),(35,417332850),(38,5242877)]
private def b6wq : List (ℤ × Form) := [(2625631263129600,NonzeroSquareRowTable.r0.form),(437605210521600,NonzeroSquareRowTable.r1.form),(834665700,NonzeroSquareRowTable.r5.form),(104655853558169600,NonzeroSquareRowTable.r8.form),(1750420842086400,NonzeroSquareRowTable.r10.form),(-1251998550,NonzeroSquareRowTable.r11.form),(-1251998550,NonzeroSquareRowTable.r12.form),(-48234468400,NonzeroSquareRowTable.r13.form),(-417333248,NonzeroSquareRowTable.r14.form),(-422576125,NonzeroSquareRowTable.r15.form),(-3349149350,NonzeroSquareRowTable.r16.form),(2097150800,NonzeroSquareRowTable.r18.form),(1674574675,NonzeroSquareRowTable.r19.form),(417332850,NonzeroSquareRowTable.r20.form),(417332850,NonzeroSquareRowTable.r21.form),(417332850,NonzeroSquareRowTable.r22.form),(-834665700,NonzeroSquareRowTable.r23.form),(208666425,NonzeroSquareRowTable.r25.form),(417332850,NonzeroSquareRowTable.r27.form),(208666425,NonzeroSquareRowTable.r28.form),(208666425,NonzeroSquareRowTable.r29.form),(208666425,NonzeroSquareRowTable.r31.form),(417332850,NonzeroSquareRowTable.r35.form),(5242877,NonzeroSquareRowTable.r38.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 558043172432748 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(0,5007998976),(1,1669332992),(2,2503999488),(3,2503999488),(8,85521858560),(9,417333248),(11,-2388),(12,-2388),(13,-36800),(15,-4),(16,-3988),(18,1600),(19,1994),(20,199),(21,199),(22,199),(23,-398),(24,-796),(25,796),(27,398),(28,796),(29,796),(32,796),(36,398),(38,4)]
private def b7wq : List (ℤ × Form) := [(5007998976,NonzeroSquareRowTable.r0.form),(1669332992,NonzeroSquareRowTable.r1.form),(2503999488,NonzeroSquareRowTable.r2.form),(2503999488,NonzeroSquareRowTable.r3.form),(85521858560,NonzeroSquareRowTable.r8.form),(417333248,NonzeroSquareRowTable.r9.form),(-2388,NonzeroSquareRowTable.r11.form),(-2388,NonzeroSquareRowTable.r12.form),(-36800,NonzeroSquareRowTable.r13.form),(-4,NonzeroSquareRowTable.r15.form),(-3988,NonzeroSquareRowTable.r16.form),(1600,NonzeroSquareRowTable.r18.form),(1994,NonzeroSquareRowTable.r19.form),(199,NonzeroSquareRowTable.r20.form),(199,NonzeroSquareRowTable.r21.form),(199,NonzeroSquareRowTable.r22.form),(-398,NonzeroSquareRowTable.r23.form),(-796,NonzeroSquareRowTable.r24.form),(796,NonzeroSquareRowTable.r25.form),(398,NonzeroSquareRowTable.r27.form),(796,NonzeroSquareRowTable.r28.form),(796,NonzeroSquareRowTable.r29.form),(796,NonzeroSquareRowTable.r32.form),(398,NonzeroSquareRowTable.r36.form),(4,NonzeroSquareRowTable.r38.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 616040588 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(0,565552975112872564615255425024),(1,94258829185478760769209237504),(5,801343380289876295731200),(6,4150546648707528479635144704000),(10,377035316741915043076836950016),(11,-2248811542425346872449112),(12,-269676673466144830997112),(13,359568897954859774662816),(14,-400672072255602759303168),(15,1046625337606702841496852),(16,1709287061109227623099428),(17,339642411217551272949908),(18,339639940499183419958908),(20,400671690144938147865600),(21,556061422973049749965548),(22,400671690144938147865600),(23,-179784448977429887331408),(25,44946112244357471832852),(26,-310779465656223204199896),(27,89892224488714943665704),(28,44946112244357471832852),(29,44946112244357471832852),(30,621558931312446408399792),(31,44946112244357471832852),(34,155389732828111602099948),(35,400671690144938147865600),(39,12058615)]
private def b8wq : List (ℤ × Form) := [(565552975112872564615255425024,NonzeroSquareRowTable.r0.form),(94258829185478760769209237504,NonzeroSquareRowTable.r1.form),(801343380289876295731200,NonzeroSquareRowTable.r5.form),(4150546648707528479635144704000,NonzeroSquareRowTable.r6.form),(377035316741915043076836950016,NonzeroSquareRowTable.r10.form),(-2248811542425346872449112,NonzeroSquareRowTable.r11.form),(-269676673466144830997112,NonzeroSquareRowTable.r12.form),(359568897954859774662816,NonzeroSquareRowTable.r13.form),(-400672072255602759303168,NonzeroSquareRowTable.r14.form),(1046625337606702841496852,NonzeroSquareRowTable.r15.form),(1709287061109227623099428,NonzeroSquareRowTable.r16.form),(339642411217551272949908,NonzeroSquareRowTable.r17.form),(339639940499183419958908,NonzeroSquareRowTable.r18.form),(400671690144938147865600,NonzeroSquareRowTable.r20.form),(556061422973049749965548,NonzeroSquareRowTable.r21.form),(400671690144938147865600,NonzeroSquareRowTable.r22.form),(-179784448977429887331408,NonzeroSquareRowTable.r23.form),(44946112244357471832852,NonzeroSquareRowTable.r25.form),(-310779465656223204199896,NonzeroSquareRowTable.r26.form),(89892224488714943665704,NonzeroSquareRowTable.r27.form),(44946112244357471832852,NonzeroSquareRowTable.r28.form),(44946112244357471832852,NonzeroSquareRowTable.r29.form),(621558931312446408399792,NonzeroSquareRowTable.r30.form),(44946112244357471832852,NonzeroSquareRowTable.r31.form),(155389732828111602099948,NonzeroSquareRowTable.r34.form),(400671690144938147865600,NonzeroSquareRowTable.r35.form),(12058615,NonzeroSquareRowTable.r39.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 9569676905285848631447497272 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(0,1510224511365967276670976),(1,503408170455322425556992),(2,755112255682983638335488),(3,755112255682983638335488),(6,1931602930093827223977984),(7,210614803054557589929984),(8,1318354114630099402752000),(9,125852042613830606389248),(11,-1641191216211220980),(12,-820560128412496980),(13,571578377555137980),(15,600109303540375740),(17,1024461917000),(20,60010930354037574),(21,60010930354037574),(22,60010930354037574),(23,-120021860708075148),(24,-240043721416150296),(25,240043721416150296),(27,120021860708075148),(28,240043721416150296),(29,240043721416150296),(32,240043721416150296),(36,120021860708075148),(39,5)]
private def b9wq : List (ℤ × Form) := [(1510224511365967276670976,NonzeroSquareRowTable.r0.form),(503408170455322425556992,NonzeroSquareRowTable.r1.form),(755112255682983638335488,NonzeroSquareRowTable.r2.form),(755112255682983638335488,NonzeroSquareRowTable.r3.form),(1931602930093827223977984,NonzeroSquareRowTable.r6.form),(210614803054557589929984,NonzeroSquareRowTable.r7.form),(1318354114630099402752000,NonzeroSquareRowTable.r8.form),(125852042613830606389248,NonzeroSquareRowTable.r9.form),(-1641191216211220980,NonzeroSquareRowTable.r11.form),(-820560128412496980,NonzeroSquareRowTable.r12.form),(571578377555137980,NonzeroSquareRowTable.r13.form),(600109303540375740,NonzeroSquareRowTable.r15.form),(1024461917000,NonzeroSquareRowTable.r17.form),(60010930354037574,NonzeroSquareRowTable.r20.form),(60010930354037574,NonzeroSquareRowTable.r21.form),(60010930354037574,NonzeroSquareRowTable.r22.form),(-120021860708075148,NonzeroSquareRowTable.r23.form),(-240043721416150296,NonzeroSquareRowTable.r24.form),(240043721416150296,NonzeroSquareRowTable.r25.form),(120021860708075148,NonzeroSquareRowTable.r27.form),(240043721416150296,NonzeroSquareRowTable.r28.form),(240043721416150296,NonzeroSquareRowTable.r29.form),(240043721416150296,NonzeroSquareRowTable.r32.form),(120021860708075148,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 87756716496825469448720 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(0,710985783597030838930268749824),(1,118497630599505139821711458304),(5,847575225027933201577800),(6,3970087964077695560055993139200),(10,473990522398020559286845833216),(11,-2232109903180468749516612),(12,-339024440573230189767012),(13,452032587430973586356016),(14,-423788016669713699438592),(15,960583371885676598166804),(16,1553897328281116020999480),(17,288842961675453548949092),(18,288840598379703603977292),(20,579177345342078202888848),(21,268397879685854998688952),(22,268397879685854998688952),(23,-226016293715486793178008),(25,56504073428871698294502),(26,-310779465656223204199896),(27,113008146857743396589004),(28,56504073428871698294502),(29,56504073428871698294502),(30,621558931312446408399792),(31,56504073428871698294502),(35,423787612513966600788900),(37,310779465656223204199896),(39,11534327)]
private def b10wq : List (ℤ × Form) := [(710985783597030838930268749824,NonzeroSquareRowTable.r0.form),(118497630599505139821711458304,NonzeroSquareRowTable.r1.form),(847575225027933201577800,NonzeroSquareRowTable.r5.form),(3970087964077695560055993139200,NonzeroSquareRowTable.r6.form),(473990522398020559286845833216,NonzeroSquareRowTable.r10.form),(-2232109903180468749516612,NonzeroSquareRowTable.r11.form),(-339024440573230189767012,NonzeroSquareRowTable.r12.form),(452032587430973586356016,NonzeroSquareRowTable.r13.form),(-423788016669713699438592,NonzeroSquareRowTable.r14.form),(960583371885676598166804,NonzeroSquareRowTable.r15.form),(1553897328281116020999480,NonzeroSquareRowTable.r16.form),(288842961675453548949092,NonzeroSquareRowTable.r17.form),(288840598379703603977292,NonzeroSquareRowTable.r18.form),(579177345342078202888848,NonzeroSquareRowTable.r20.form),(268397879685854998688952,NonzeroSquareRowTable.r21.form),(268397879685854998688952,NonzeroSquareRowTable.r22.form),(-226016293715486793178008,NonzeroSquareRowTable.r23.form),(56504073428871698294502,NonzeroSquareRowTable.r25.form),(-310779465656223204199896,NonzeroSquareRowTable.r26.form),(113008146857743396589004,NonzeroSquareRowTable.r27.form),(56504073428871698294502,NonzeroSquareRowTable.r28.form),(56504073428871698294502,NonzeroSquareRowTable.r29.form),(621558931312446408399792,NonzeroSquareRowTable.r30.form),(56504073428871698294502,NonzeroSquareRowTable.r31.form),(423787612513966600788900,NonzeroSquareRowTable.r35.form),(310779465656223204199896,NonzeroSquareRowTable.r37.form),(11534327,NonzeroSquareRowTable.r39.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 53265869843693300978004641186 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(0,1510224511365967276670976),(1,503408170455322425556992),(2,755112255682983638335488),(3,755112255682983638335488),(6,1931602930093827223977984),(7,210614803054557589929984),(8,1318354114630099402752000),(9,125852042613830606389248),(11,-1641191216211220980),(12,-820560128412496980),(13,571578377555137980),(15,600109303540375740),(17,1024461917000),(20,60010930354037574),(21,60010930354037574),(22,60010930354037574),(23,-120021860708075148),(24,-240043721416150296),(25,240043721416150296),(27,120021860708075148),(28,240043721416150296),(29,240043721416150296),(32,240043721416150296),(36,120021860708075148),(39,5)]
private def b11wq : List (ℤ × Form) := [(1510224511365967276670976,NonzeroSquareRowTable.r0.form),(503408170455322425556992,NonzeroSquareRowTable.r1.form),(755112255682983638335488,NonzeroSquareRowTable.r2.form),(755112255682983638335488,NonzeroSquareRowTable.r3.form),(1931602930093827223977984,NonzeroSquareRowTable.r6.form),(210614803054557589929984,NonzeroSquareRowTable.r7.form),(1318354114630099402752000,NonzeroSquareRowTable.r8.form),(125852042613830606389248,NonzeroSquareRowTable.r9.form),(-1641191216211220980,NonzeroSquareRowTable.r11.form),(-820560128412496980,NonzeroSquareRowTable.r12.form),(571578377555137980,NonzeroSquareRowTable.r13.form),(600109303540375740,NonzeroSquareRowTable.r15.form),(1024461917000,NonzeroSquareRowTable.r17.form),(60010930354037574,NonzeroSquareRowTable.r20.form),(60010930354037574,NonzeroSquareRowTable.r21.form),(60010930354037574,NonzeroSquareRowTable.r22.form),(-120021860708075148,NonzeroSquareRowTable.r23.form),(-240043721416150296,NonzeroSquareRowTable.r24.form),(240043721416150296,NonzeroSquareRowTable.r25.form),(120021860708075148,NonzeroSquareRowTable.r27.form),(240043721416150296,NonzeroSquareRowTable.r28.form),(240043721416150296,NonzeroSquareRowTable.r29.form),(240043721416150296,NonzeroSquareRowTable.r32.form),(120021860708075148,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 87756716496825469448720 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(0,452437960594286956506563739648),(1,75406326765714492751093956608),(5,641074859502812023261500),(6,3320437090960739735265764966400),(10,301625307062857971004375826432),(11,-1799047017838967653165974),(12,-215739231392997244122774),(13,287652308523996325497032),(14,-320537735440011739791360),(15,837300112944014569764004),(16,1367433939412238116410706),(17,271673955902663046701032),(18,271669687471177002483432),(20,320537429751406011630750),(21,444849606061609476758996),(22,320537429751406011630750),(23,-143826154261998162748516),(25,35956538565499540687129),(26,-248624352620406930256492),(27,71913077130999081374258),(28,35956538565499540687129),(29,35956538565499540687129),(30,497248705240813860512984),(31,35956538565499540687129),(34,124312176310203465128246),(35,320537429751406011630750),(40,9646892)]
private def b12wq : List (ℤ × Form) := [(452437960594286956506563739648,NonzeroSquareRowTable.r0.form),(75406326765714492751093956608,NonzeroSquareRowTable.r1.form),(641074859502812023261500,NonzeroSquareRowTable.r5.form),(3320437090960739735265764966400,NonzeroSquareRowTable.r6.form),(301625307062857971004375826432,NonzeroSquareRowTable.r10.form),(-1799047017838967653165974,NonzeroSquareRowTable.r11.form),(-215739231392997244122774,NonzeroSquareRowTable.r12.form),(287652308523996325497032,NonzeroSquareRowTable.r13.form),(-320537735440011739791360,NonzeroSquareRowTable.r14.form),(837300112944014569764004,NonzeroSquareRowTable.r15.form),(1367433939412238116410706,NonzeroSquareRowTable.r16.form),(271673955902663046701032,NonzeroSquareRowTable.r17.form),(271669687471177002483432,NonzeroSquareRowTable.r18.form),(320537429751406011630750,NonzeroSquareRowTable.r20.form),(444849606061609476758996,NonzeroSquareRowTable.r21.form),(320537429751406011630750,NonzeroSquareRowTable.r22.form),(-143826154261998162748516,NonzeroSquareRowTable.r23.form),(35956538565499540687129,NonzeroSquareRowTable.r25.form),(-248624352620406930256492,NonzeroSquareRowTable.r26.form),(71913077130999081374258,NonzeroSquareRowTable.r27.form),(35956538565499540687129,NonzeroSquareRowTable.r28.form),(35956538565499540687129,NonzeroSquareRowTable.r29.form),(497248705240813860512984,NonzeroSquareRowTable.r30.form),(35956538565499540687129,NonzeroSquareRowTable.r31.form),(124312176310203465128246,NonzeroSquareRowTable.r34.form),(320537429751406011630750,NonzeroSquareRowTable.r35.form),(9646892,NonzeroSquareRowTable.r40.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 7685741861394549348973192449 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(0,3020448815325297569169408),(1,1006816271775099189723136),(2,1510224407662648784584704),(3,1510224407662648784584704),(6,3863210577214061928251392),(7,421234559486549548859392),(8,2636989632976235003904000),(9,251704067943774797430784),(11,-3282384582776717900),(12,-1641122519880221900),(13,1143022406530027840),(15,1200218524664758670),(17,4424670128000),(20,120021852466475867),(21,120021852466475867),(22,120021852466475867),(23,-240043704932951734),(24,-480087409865903468),(25,480087409865903468),(27,240043704932951734),(28,480087409865903468),(29,480087409865903468),(32,480087409865903468),(36,240043704932951734),(40,10)]
private def b13wq : List (ℤ × Form) := [(3020448815325297569169408,NonzeroSquareRowTable.r0.form),(1006816271775099189723136,NonzeroSquareRowTable.r1.form),(1510224407662648784584704,NonzeroSquareRowTable.r2.form),(1510224407662648784584704,NonzeroSquareRowTable.r3.form),(3863210577214061928251392,NonzeroSquareRowTable.r6.form),(421234559486549548859392,NonzeroSquareRowTable.r7.form),(2636989632976235003904000,NonzeroSquareRowTable.r8.form),(251704067943774797430784,NonzeroSquareRowTable.r9.form),(-3282384582776717900,NonzeroSquareRowTable.r11.form),(-1641122519880221900,NonzeroSquareRowTable.r12.form),(1143022406530027840,NonzeroSquareRowTable.r13.form),(1200218524664758670,NonzeroSquareRowTable.r15.form),(4424670128000,NonzeroSquareRowTable.r17.form),(120021852466475867,NonzeroSquareRowTable.r20.form),(120021852466475867,NonzeroSquareRowTable.r21.form),(120021852466475867,NonzeroSquareRowTable.r22.form),(-240043704932951734,NonzeroSquareRowTable.r23.form),(-480087409865903468,NonzeroSquareRowTable.r24.form),(480087409865903468,NonzeroSquareRowTable.r25.form),(240043704932951734,NonzeroSquareRowTable.r27.form),(480087409865903468,NonzeroSquareRowTable.r28.form),(480087409865903468,NonzeroSquareRowTable.r29.form),(480087409865903468,NonzeroSquareRowTable.r32.form),(240043704932951734,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r40.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 175542457602472233035890 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(0,4265886197328858582463713116160),(1,710981032888143097077285519360),(5,5085453990340922788299600),(6,23820526148776154808273233510400),(10,2843924131552572388309142077440),(11,-13392645047237879462593530),(12,-2034133051552228251678330),(13,2712177402069637668904440),(14,-2542729420106202919993344),(15,5763498340858332205525710),(16,9323413223265259884618450),(17,1732770328380916819144856),(18,1732739707025642728831256),(20,3475068317496987382611645),(21,1610385672843935405687955),(22,1610385672843935405687955),(23,-1356088701034818834452220),(25,339022175258704708613055),(26,-1864682644653051976923690),(27,678044350517409417226110),(28,339022175258704708613055),(29,339022175258704708613055),(30,3729365289306103953847380),(31,339022175258704708613055),(35,2542726995170461394149800),(37,1864682644653051976923690),(40,69205962)]
private def b14wq : List (ℤ × Form) := [(4265886197328858582463713116160,NonzeroSquareRowTable.r0.form),(710981032888143097077285519360,NonzeroSquareRowTable.r1.form),(5085453990340922788299600,NonzeroSquareRowTable.r5.form),(23820526148776154808273233510400,NonzeroSquareRowTable.r6.form),(2843924131552572388309142077440,NonzeroSquareRowTable.r10.form),(-13392645047237879462593530,NonzeroSquareRowTable.r11.form),(-2034133051552228251678330,NonzeroSquareRowTable.r12.form),(2712177402069637668904440,NonzeroSquareRowTable.r13.form),(-2542729420106202919993344,NonzeroSquareRowTable.r14.form),(5763498340858332205525710,NonzeroSquareRowTable.r15.form),(9323413223265259884618450,NonzeroSquareRowTable.r16.form),(1732770328380916819144856,NonzeroSquareRowTable.r17.form),(1732739707025642728831256,NonzeroSquareRowTable.r18.form),(3475068317496987382611645,NonzeroSquareRowTable.r20.form),(1610385672843935405687955,NonzeroSquareRowTable.r21.form),(1610385672843935405687955,NonzeroSquareRowTable.r22.form),(-1356088701034818834452220,NonzeroSquareRowTable.r23.form),(339022175258704708613055,NonzeroSquareRowTable.r25.form),(-1864682644653051976923690,NonzeroSquareRowTable.r26.form),(678044350517409417226110,NonzeroSquareRowTable.r27.form),(339022175258704708613055,NonzeroSquareRowTable.r28.form),(339022175258704708613055,NonzeroSquareRowTable.r29.form),(3729365289306103953847380,NonzeroSquareRowTable.r30.form),(339022175258704708613055,NonzeroSquareRowTable.r31.form),(2542726995170461394149800,NonzeroSquareRowTable.r35.form),(1864682644653051976923690,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r40.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 319811269319857107278881403845 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(0,3020448815325297569169408),(1,1006816271775099189723136),(2,1510224407662648784584704),(3,1510224407662648784584704),(6,3863210577214061928251392),(7,421234559486549548859392),(8,2636989632976235003904000),(9,251704067943774797430784),(11,-3282384582776717900),(12,-1641122519880221900),(13,1143022406530027840),(15,1200218524664758670),(17,4424670128000),(20,120021852466475867),(21,120021852466475867),(22,120021852466475867),(23,-240043704932951734),(24,-480087409865903468),(25,480087409865903468),(27,240043704932951734),(28,480087409865903468),(29,480087409865903468),(32,480087409865903468),(36,240043704932951734),(40,10)]
private def b15wq : List (ℤ × Form) := [(3020448815325297569169408,NonzeroSquareRowTable.r0.form),(1006816271775099189723136,NonzeroSquareRowTable.r1.form),(1510224407662648784584704,NonzeroSquareRowTable.r2.form),(1510224407662648784584704,NonzeroSquareRowTable.r3.form),(3863210577214061928251392,NonzeroSquareRowTable.r6.form),(421234559486549548859392,NonzeroSquareRowTable.r7.form),(2636989632976235003904000,NonzeroSquareRowTable.r8.form),(251704067943774797430784,NonzeroSquareRowTable.r9.form),(-3282384582776717900,NonzeroSquareRowTable.r11.form),(-1641122519880221900,NonzeroSquareRowTable.r12.form),(1143022406530027840,NonzeroSquareRowTable.r13.form),(1200218524664758670,NonzeroSquareRowTable.r15.form),(4424670128000,NonzeroSquareRowTable.r17.form),(120021852466475867,NonzeroSquareRowTable.r20.form),(120021852466475867,NonzeroSquareRowTable.r21.form),(120021852466475867,NonzeroSquareRowTable.r22.form),(-240043704932951734,NonzeroSquareRowTable.r23.form),(-480087409865903468,NonzeroSquareRowTable.r24.form),(480087409865903468,NonzeroSquareRowTable.r25.form),(240043704932951734,NonzeroSquareRowTable.r27.form),(480087409865903468,NonzeroSquareRowTable.r28.form),(480087409865903468,NonzeroSquareRowTable.r29.form),(480087409865903468,NonzeroSquareRowTable.r32.form),(240043704932951734,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r40.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 175542457602472233035890 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(0,904884759878954679637238611968),(1,150814126646492446606206435328),(5,1282149408036414280628100),(6,6640874635718402042674072780800),(10,603256506585969786424825741312),(11,-3598098466681173669009834),(12,-431482677401997890299434),(13,575310236535997187065912),(14,-641075315395270314819584),(15,1674600539612517499168364),(16,2734859296863143139511646),(17,543427857766942389044328),(18,543423904617553824258728),(20,641074704018207140314050),(21,889698276460311062087836),(22,641074704018207140314050),(23,-287655118267998593532956),(25,71913779566999648383239),(26,-497247144884207843547572),(27,143827559133999296766478),(28,71913779566999648383239),(29,71913779566999648383239),(30,994494289768415687095144),(31,71913779566999648383239),(34,248623572442103921773786),(35,641074704018207140314050),(41,9646892)]
private def b16wq : List (ℤ × Form) := [(904884759878954679637238611968,NonzeroSquareRowTable.r0.form),(150814126646492446606206435328,NonzeroSquareRowTable.r1.form),(1282149408036414280628100,NonzeroSquareRowTable.r5.form),(6640874635718402042674072780800,NonzeroSquareRowTable.r6.form),(603256506585969786424825741312,NonzeroSquareRowTable.r10.form),(-3598098466681173669009834,NonzeroSquareRowTable.r11.form),(-431482677401997890299434,NonzeroSquareRowTable.r12.form),(575310236535997187065912,NonzeroSquareRowTable.r13.form),(-641075315395270314819584,NonzeroSquareRowTable.r14.form),(1674600539612517499168364,NonzeroSquareRowTable.r15.form),(2734859296863143139511646,NonzeroSquareRowTable.r16.form),(543427857766942389044328,NonzeroSquareRowTable.r17.form),(543423904617553824258728,NonzeroSquareRowTable.r18.form),(641074704018207140314050,NonzeroSquareRowTable.r20.form),(889698276460311062087836,NonzeroSquareRowTable.r21.form),(641074704018207140314050,NonzeroSquareRowTable.r22.form),(-287655118267998593532956,NonzeroSquareRowTable.r23.form),(71913779566999648383239,NonzeroSquareRowTable.r25.form),(-497247144884207843547572,NonzeroSquareRowTable.r26.form),(143827559133999296766478,NonzeroSquareRowTable.r27.form),(71913779566999648383239,NonzeroSquareRowTable.r28.form),(71913779566999648383239,NonzeroSquareRowTable.r29.form),(994494289768415687095144,NonzeroSquareRowTable.r30.form),(71913779566999648383239,NonzeroSquareRowTable.r31.form),(248623572442103921773786,NonzeroSquareRowTable.r34.form),(641074704018207140314050,NonzeroSquareRowTable.r35.form),(9646892,NonzeroSquareRowTable.r41.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 15311483043328086221743219039 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(0,6040898043450212436934656),(1,2013632681150070812311552),(2,3020449021725106218467328),(3,3020449021725106218467328),(6,7726411717799826522374144),(7,842459211937418150150144),(8,5273416456762559561728000),(9,503408170287517703077888),(11,-6564764862656611900),(12,-3282240512555899900),(13,2286313509458443880),(15,2400437213361347690),(17,4097847668000),(20,240043721336134769),(21,240043721336134769),(22,240043721336134769),(23,-480087442672269538),(24,-960174885344539076),(25,960174885344539076),(27,480087442672269538),(28,960174885344539076),(29,960174885344539076),(32,960174885344539076),(36,480087442672269538),(41,10)]
private def b17wq : List (ℤ × Form) := [(6040898043450212436934656,NonzeroSquareRowTable.r0.form),(2013632681150070812311552,NonzeroSquareRowTable.r1.form),(3020449021725106218467328,NonzeroSquareRowTable.r2.form),(3020449021725106218467328,NonzeroSquareRowTable.r3.form),(7726411717799826522374144,NonzeroSquareRowTable.r6.form),(842459211937418150150144,NonzeroSquareRowTable.r7.form),(5273416456762559561728000,NonzeroSquareRowTable.r8.form),(503408170287517703077888,NonzeroSquareRowTable.r9.form),(-6564764862656611900,NonzeroSquareRowTable.r11.form),(-3282240512555899900,NonzeroSquareRowTable.r12.form),(2286313509458443880,NonzeroSquareRowTable.r13.form),(2400437213361347690,NonzeroSquareRowTable.r15.form),(4097847668000,NonzeroSquareRowTable.r17.form),(240043721336134769,NonzeroSquareRowTable.r20.form),(240043721336134769,NonzeroSquareRowTable.r21.form),(240043721336134769,NonzeroSquareRowTable.r22.form),(-480087442672269538,NonzeroSquareRowTable.r23.form),(-960174885344539076,NonzeroSquareRowTable.r24.form),(960174885344539076,NonzeroSquareRowTable.r25.form),(480087442672269538,NonzeroSquareRowTable.r27.form),(960174885344539076,NonzeroSquareRowTable.r28.form),(960174885344539076,NonzeroSquareRowTable.r29.form),(960174885344539076,NonzeroSquareRowTable.r32.form),(480087442672269538,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r41.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 351026865870265156303030 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(0,8531829400320331486302421647360),(1,1421971566720055247717070274560),(5,10170902696944863654871200),(6,47641055553051861103661599948800),(10,5687886266880220990868281098240),(11,-26785318829237076086980830),(12,-4068293285522619002486430),(13,5424391047363492003315240),(14,-5085456198341395394592768),(15,11527000458785736655700010),(16,18646767933157794133033950),(17,3466115538950092263170272),(18,3466087179401092923508672),(20,6950128141788211240738995),(21,3220774555156652414132205),(22,3220774555156652414132205),(23,-2712195523681746001657620),(25,678048880920436500414405),(26,-3729353586631558826606790),(27,1356097761840873000828810),(28,678048880920436500414405),(29,678048880920436500414405),(30,7458707173263117653213580),(31,678048880920436500414405),(35,5085451348472431827435600),(37,3729353586631558826606790),(41,69205962)]
private def b18wq : List (ℤ × Form) := [(8531829400320331486302421647360,NonzeroSquareRowTable.r0.form),(1421971566720055247717070274560,NonzeroSquareRowTable.r1.form),(10170902696944863654871200,NonzeroSquareRowTable.r5.form),(47641055553051861103661599948800,NonzeroSquareRowTable.r6.form),(5687886266880220990868281098240,NonzeroSquareRowTable.r10.form),(-26785318829237076086980830,NonzeroSquareRowTable.r11.form),(-4068293285522619002486430,NonzeroSquareRowTable.r12.form),(5424391047363492003315240,NonzeroSquareRowTable.r13.form),(-5085456198341395394592768,NonzeroSquareRowTable.r14.form),(11527000458785736655700010,NonzeroSquareRowTable.r15.form),(18646767933157794133033950,NonzeroSquareRowTable.r16.form),(3466115538950092263170272,NonzeroSquareRowTable.r17.form),(3466087179401092923508672,NonzeroSquareRowTable.r18.form),(6950128141788211240738995,NonzeroSquareRowTable.r20.form),(3220774555156652414132205,NonzeroSquareRowTable.r21.form),(3220774555156652414132205,NonzeroSquareRowTable.r22.form),(-2712195523681746001657620,NonzeroSquareRowTable.r23.form),(678048880920436500414405,NonzeroSquareRowTable.r25.form),(-3729353586631558826606790,NonzeroSquareRowTable.r26.form),(1356097761840873000828810,NonzeroSquareRowTable.r27.form),(678048880920436500414405,NonzeroSquareRowTable.r28.form),(678048880920436500414405,NonzeroSquareRowTable.r29.form),(7458707173263117653213580,NonzeroSquareRowTable.r30.form),(678048880920436500414405,NonzeroSquareRowTable.r31.form),(5085451348472431827435600,NonzeroSquareRowTable.r35.form),(3729353586631558826606790,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r41.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 639190437911073350018761333775 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(0,6040898043450212436934656),(1,2013632681150070812311552),(2,3020449021725106218467328),(3,3020449021725106218467328),(6,7726411717799826522374144),(7,842459211937418150150144),(8,5273416456762559561728000),(9,503408170287517703077888),(11,-6564764862656611900),(12,-3282240512555899900),(13,2286313509458443880),(15,2400437213361347690),(17,4097847668000),(20,240043721336134769),(21,240043721336134769),(22,240043721336134769),(23,-480087442672269538),(24,-960174885344539076),(25,960174885344539076),(27,480087442672269538),(28,960174885344539076),(29,960174885344539076),(32,960174885344539076),(36,480087442672269538),(41,10)]
private def b19wq : List (ℤ × Form) := [(6040898043450212436934656,NonzeroSquareRowTable.r0.form),(2013632681150070812311552,NonzeroSquareRowTable.r1.form),(3020449021725106218467328,NonzeroSquareRowTable.r2.form),(3020449021725106218467328,NonzeroSquareRowTable.r3.form),(7726411717799826522374144,NonzeroSquareRowTable.r6.form),(842459211937418150150144,NonzeroSquareRowTable.r7.form),(5273416456762559561728000,NonzeroSquareRowTable.r8.form),(503408170287517703077888,NonzeroSquareRowTable.r9.form),(-6564764862656611900,NonzeroSquareRowTable.r11.form),(-3282240512555899900,NonzeroSquareRowTable.r12.form),(2286313509458443880,NonzeroSquareRowTable.r13.form),(2400437213361347690,NonzeroSquareRowTable.r15.form),(4097847668000,NonzeroSquareRowTable.r17.form),(240043721336134769,NonzeroSquareRowTable.r20.form),(240043721336134769,NonzeroSquareRowTable.r21.form),(240043721336134769,NonzeroSquareRowTable.r22.form),(-480087442672269538,NonzeroSquareRowTable.r23.form),(-960174885344539076,NonzeroSquareRowTable.r24.form),(960174885344539076,NonzeroSquareRowTable.r25.form),(480087442672269538,NonzeroSquareRowTable.r27.form),(960174885344539076,NonzeroSquareRowTable.r28.form),(960174885344539076,NonzeroSquareRowTable.r29.form),(960174885344539076,NonzeroSquareRowTable.r32.form),(480087442672269538,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r41.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 351026865870265156303030 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(0,4524379604434662446329787056128),(1,754063267405777074388297842688),(5,6410748592891181269905900),(6,33204370898539179728946855936000),(10,3016253069623108297553191370752),(11,-17990470172392769897116014),(12,-2157392313210803244748014),(13,2876523084281070992997352),(14,-3205377353331646897586176),(15,8373001126649110461507044),(16,13674339389564275876869866),(17,2716739558120932228632696),(18,2716696873806071786456696),(20,3205374296445590634952950),(21,4448496059133252078304756),(22,3205374296445590634952950),(23,-1438261542140535496498676),(25,359565385535133874124669),(26,-2486243525375322886703612),(27,719130771070267748249338),(28,359565385535133874124669),(29,359565385535133874124669),(30,4972487050750645773407224),(31,359565385535133874124669),(34,1243121762687661443351806),(35,3205374296445590634952950),(42,48234460)]
private def b20wq : List (ℤ × Form) := [(4524379604434662446329787056128,NonzeroSquareRowTable.r0.form),(754063267405777074388297842688,NonzeroSquareRowTable.r1.form),(6410748592891181269905900,NonzeroSquareRowTable.r5.form),(33204370898539179728946855936000,NonzeroSquareRowTable.r6.form),(3016253069623108297553191370752,NonzeroSquareRowTable.r10.form),(-17990470172392769897116014,NonzeroSquareRowTable.r11.form),(-2157392313210803244748014,NonzeroSquareRowTable.r12.form),(2876523084281070992997352,NonzeroSquareRowTable.r13.form),(-3205377353331646897586176,NonzeroSquareRowTable.r14.form),(8373001126649110461507044,NonzeroSquareRowTable.r15.form),(13674339389564275876869866,NonzeroSquareRowTable.r16.form),(2716739558120932228632696,NonzeroSquareRowTable.r17.form),(2716696873806071786456696,NonzeroSquareRowTable.r18.form),(3205374296445590634952950,NonzeroSquareRowTable.r20.form),(4448496059133252078304756,NonzeroSquareRowTable.r21.form),(3205374296445590634952950,NonzeroSquareRowTable.r22.form),(-1438261542140535496498676,NonzeroSquareRowTable.r23.form),(359565385535133874124669,NonzeroSquareRowTable.r25.form),(-2486243525375322886703612,NonzeroSquareRowTable.r26.form),(719130771070267748249338,NonzeroSquareRowTable.r27.form),(359565385535133874124669,NonzeroSquareRowTable.r28.form),(359565385535133874124669,NonzeroSquareRowTable.r29.form),(4972487050750645773407224,NonzeroSquareRowTable.r30.form),(359565385535133874124669,NonzeroSquareRowTable.r31.form),(1243121762687661443351806,NonzeroSquareRowTable.r34.form),(3205374296445590634952950,NonzeroSquareRowTable.r35.form),(48234460,NonzeroSquareRowTable.r42.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 76857418588299135546868041509 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(0,6040897628636938468589568),(1,2013632542878979489529856),(2,3020448814318469234294784),(3,3020448814318469234294784),(6,7726421151852641482964992),(7,842469118692286888148992),(8,5273979264194631958528000),(9,503408135719744872382464),(11,-6564769163365163780),(12,-3282245038666355780),(13,2286044812297947640),(15,2400437048529362070),(17,8849340256000),(20,240043704852936207),(21,240043704852936207),(22,240043704852936207),(23,-480087409705872414),(24,-960174819411744828),(25,960174819411744828),(27,480087409705872414),(28,960174819411744828),(29,960174819411744828),(32,960174819411744828),(36,480087409705872414),(42,10)]
private def b21wq : List (ℤ × Form) := [(6040897628636938468589568,NonzeroSquareRowTable.r0.form),(2013632542878979489529856,NonzeroSquareRowTable.r1.form),(3020448814318469234294784,NonzeroSquareRowTable.r2.form),(3020448814318469234294784,NonzeroSquareRowTable.r3.form),(7726421151852641482964992,NonzeroSquareRowTable.r6.form),(842469118692286888148992,NonzeroSquareRowTable.r7.form),(5273979264194631958528000,NonzeroSquareRowTable.r8.form),(503408135719744872382464,NonzeroSquareRowTable.r9.form),(-6564769163365163780,NonzeroSquareRowTable.r11.form),(-3282245038666355780,NonzeroSquareRowTable.r12.form),(2286044812297947640,NonzeroSquareRowTable.r13.form),(2400437048529362070,NonzeroSquareRowTable.r15.form),(8849340256000,NonzeroSquareRowTable.r17.form),(240043704852936207,NonzeroSquareRowTable.r20.form),(240043704852936207,NonzeroSquareRowTable.r21.form),(240043704852936207,NonzeroSquareRowTable.r22.form),(-480087409705872414,NonzeroSquareRowTable.r23.form),(-960174819411744828,NonzeroSquareRowTable.r24.form),(960174819411744828,NonzeroSquareRowTable.r25.form),(480087409705872414,NonzeroSquareRowTable.r27.form),(960174819411744828,NonzeroSquareRowTable.r28.form),(960174819411744828,NonzeroSquareRowTable.r29.form),(960174819411744828,NonzeroSquareRowTable.r32.form),(480087409705872414,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r42.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 351084915087907744579930 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(0,8531772391813678584066622881792),(1,1421962065302279764011103813632),(5,10170907977291510812536800),(6,47641052281671823999536149299200),(10,5687848261209119056044415254528),(11,-26785290085547210017968546),(12,-4068266101748313228638946),(13,5424354802331084304851928),(14,-5085458838517236841316352),(15,11526996677874281888749782),(16,18646826440314921650277090),(17,3465540655606483314070880),(18,3465479412895935133443680),(20,6950136632677247571296109),(21,3220771344614263241240691),(22,3220771344614263241240691),(23,-2712177401165542152425964),(25,678044350291385538106491),(26,-3729365288062984330055418),(27,1356088700582771076212982),(28,678044350291385538106491),(29,678044350291385538106491),(30,7458730576125968660110836),(31,678044350291385538106491),(35,5085453988645755406268400),(37,3729365288062984330055418),(42,69205962)]
private def b22wq : List (ℤ × Form) := [(8531772391813678584066622881792,NonzeroSquareRowTable.r0.form),(1421962065302279764011103813632,NonzeroSquareRowTable.r1.form),(10170907977291510812536800,NonzeroSquareRowTable.r5.form),(47641052281671823999536149299200,NonzeroSquareRowTable.r6.form),(5687848261209119056044415254528,NonzeroSquareRowTable.r10.form),(-26785290085547210017968546,NonzeroSquareRowTable.r11.form),(-4068266101748313228638946,NonzeroSquareRowTable.r12.form),(5424354802331084304851928,NonzeroSquareRowTable.r13.form),(-5085458838517236841316352,NonzeroSquareRowTable.r14.form),(11526996677874281888749782,NonzeroSquareRowTable.r15.form),(18646826440314921650277090,NonzeroSquareRowTable.r16.form),(3465540655606483314070880,NonzeroSquareRowTable.r17.form),(3465479412895935133443680,NonzeroSquareRowTable.r18.form),(6950136632677247571296109,NonzeroSquareRowTable.r20.form),(3220771344614263241240691,NonzeroSquareRowTable.r21.form),(3220771344614263241240691,NonzeroSquareRowTable.r22.form),(-2712177401165542152425964,NonzeroSquareRowTable.r23.form),(678044350291385538106491,NonzeroSquareRowTable.r25.form),(-3729365288062984330055418,NonzeroSquareRowTable.r26.form),(1356088700582771076212982,NonzeroSquareRowTable.r27.form),(678044350291385538106491,NonzeroSquareRowTable.r28.form),(678044350291385538106491,NonzeroSquareRowTable.r29.form),(7458730576125968660110836,NonzeroSquareRowTable.r30.form),(678044350291385538106491,NonzeroSquareRowTable.r31.form),(5085453988645755406268400,NonzeroSquareRowTable.r35.form),(3729365288062984330055418,NonzeroSquareRowTable.r37.form),(69205962,NonzeroSquareRowTable.r42.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 639622538426467952840468447233 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(0,6040897628636938468589568),(1,2013632542878979489529856),(2,3020448814318469234294784),(3,3020448814318469234294784),(6,7726421151852641482964992),(7,842469118692286888148992),(8,5273979264194631958528000),(9,503408135719744872382464),(11,-6564769163365163780),(12,-3282245038666355780),(13,2286044812297947640),(15,2400437048529362070),(17,8849340256000),(20,240043704852936207),(21,240043704852936207),(22,240043704852936207),(23,-480087409705872414),(24,-960174819411744828),(25,960174819411744828),(27,480087409705872414),(28,960174819411744828),(29,960174819411744828),(32,960174819411744828),(36,480087409705872414),(42,10)]
private def b23wq : List (ℤ × Form) := [(6040897628636938468589568,NonzeroSquareRowTable.r0.form),(2013632542878979489529856,NonzeroSquareRowTable.r1.form),(3020448814318469234294784,NonzeroSquareRowTable.r2.form),(3020448814318469234294784,NonzeroSquareRowTable.r3.form),(7726421151852641482964992,NonzeroSquareRowTable.r6.form),(842469118692286888148992,NonzeroSquareRowTable.r7.form),(5273979264194631958528000,NonzeroSquareRowTable.r8.form),(503408135719744872382464,NonzeroSquareRowTable.r9.form),(-6564769163365163780,NonzeroSquareRowTable.r11.form),(-3282245038666355780,NonzeroSquareRowTable.r12.form),(2286044812297947640,NonzeroSquareRowTable.r13.form),(2400437048529362070,NonzeroSquareRowTable.r15.form),(8849340256000,NonzeroSquareRowTable.r17.form),(240043704852936207,NonzeroSquareRowTable.r20.form),(240043704852936207,NonzeroSquareRowTable.r21.form),(240043704852936207,NonzeroSquareRowTable.r22.form),(-480087409705872414,NonzeroSquareRowTable.r23.form),(-960174819411744828,NonzeroSquareRowTable.r24.form),(960174819411744828,NonzeroSquareRowTable.r25.form),(480087409705872414,NonzeroSquareRowTable.r27.form),(960174819411744828,NonzeroSquareRowTable.r28.form),(960174819411744828,NonzeroSquareRowTable.r29.form),(960174819411744828,NonzeroSquareRowTable.r32.form),(480087409705872414,NonzeroSquareRowTable.r36.form),(10,NonzeroSquareRowTable.r42.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 351084915087907744579930 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
