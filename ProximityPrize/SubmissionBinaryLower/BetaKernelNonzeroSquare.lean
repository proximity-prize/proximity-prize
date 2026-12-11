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
def r18 : Row := ⟨(n (-55650) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-418946) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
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
def r33 : Row := ⟨(n 208521319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n 213764194 (n (-1) (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r39 : Row := ⟨(n (-22952475775423513321652) (n 4157685134895838 (n 0 (n 4708424560 z z) z) (n 5723546321004356 z z)) (n 0 (n 11449082801111996 z z) (n (-3643063153416986) z z))), .le⟩
def r40 : Row := ⟨(n (-22952443119675581925738) (n 4157684697470696 (n 0 (n 9102643680 z z) z) (n 5723550113057234 z z)) (n 0 (n 11449085990788754 z z) (n (-3642887203687052) z z))), .le⟩
def r41 : Row := ⟨(n (-45904951526938152247270) (n 8315370265460734 (n 0 (n 9416849120 z z) z) (n 11447092636046670 z z)) (n 0 (n 22898165590297830 z z) (n (-7286126303039108) z z))), .le⟩
def r42 : Row := ⟨(n (-45904886215442289455442) (n 8315369390610450 (n 0 (n 18205287360 z z) z) (n 11447100220152426 z z)) (n 0 (n 22898171969651346 z z) (n (-7285774403579240) z z))), .le⟩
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
private def b0w : Weights := [(4,80),(8,5075107840),(13,-2420),(14,-80),(15,-80),(16,-160),(18,160),(19,80),(33,1)]
private def b0wq : List (ℤ × Form) := [(80,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-80,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r33.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 166101639 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(4,80),(8,5075107840),(13,-2420),(14,-80),(15,-80),(16,-160),(18,160),(19,80),(33,1)]
private def b0wq : List (ℤ × Form) := [(80,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-80,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r33.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 166101639 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(4,80),(8,5075107840),(13,-2420),(14,-80),(15,-80),(16,-160),(18,160),(19,80),(33,1)]
private def b0wq : List (ℤ × Form) := [(80,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-80,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r33.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 166101639 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(4,80),(8,5075107840),(13,-2420),(14,-80),(15,-80),(16,-160),(18,160),(19,80),(33,1)]
private def b0wq : List (ℤ × Form) := [(80,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-80,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r33.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 166101639 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(4,79),(8,5075107840),(13,-2420),(14,-79),(15,-80),(16,-160),(18,160),(19,80),(38,1)]
private def b0wq : List (ℤ × Form) := [(79,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-79,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r38.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 166101640 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(4,79),(8,5075107840),(13,-2420),(14,-79),(15,-80),(16,-160),(18,160),(19,80),(38,1)]
private def b0wq : List (ℤ × Form) := [(79,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-79,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r38.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 166101640 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(4,79),(8,5075107840),(13,-2420),(14,-79),(15,-80),(16,-160),(18,160),(19,80),(38,1)]
private def b0wq : List (ℤ × Form) := [(79,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-79,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r38.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 166101640 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(4,79),(8,5075107840),(13,-2420),(14,-79),(15,-80),(16,-160),(18,160),(19,80),(38,1)]
private def b0wq : List (ℤ × Form) := [(79,NonzeroSquareRowTable.r4.form),(5075107840,NonzeroSquareRowTable.r8.form),(-2420,NonzeroSquareRowTable.r13.form),(-79,NonzeroSquareRowTable.r14.form),(-80,NonzeroSquareRowTable.r15.form),(-160,NonzeroSquareRowTable.r16.form),(160,NonzeroSquareRowTable.r18.form),(80,NonzeroSquareRowTable.r19.form),(1,NonzeroSquareRowTable.r38.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 166101640 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,377427280422732643650758508544),(1,107699827911949249469665509376),(2,134385843524481426583617273856),(3,134385843524481426583617273856),(5,173313429293642658091500),(6,931702829989899365094826967040),(10,27641781074352718127810215936),(11,-624241881567302708027642),(12,-179971351825109788728122),(13,282681911586108752532048),(14,-86656797289183245762560),(15,235956984633081028845424),(16,264144752381212541210086),(17,365348169693790080),(20,54616632782349553374836),(21,78629792089732511666662),(22,54616632782349553374836),(23,-13180628335167273582368),(25,51355279880499481901963),(26,-48026318614765916583652),(27,38630396032055412462098),(28,51355279880499481901963),(29,51355279880499481901963),(30,96052637229531833167304),(31,51355279880499481901963),(34,24013159307382958291826),(35,86656714646821329045750),(39,77594568)]
private def b0wq : List (ℤ × Form) := [(377427280422732643650758508544,NonzeroSquareRowTable.r0.form),(107699827911949249469665509376,NonzeroSquareRowTable.r1.form),(134385843524481426583617273856,NonzeroSquareRowTable.r2.form),(134385843524481426583617273856,NonzeroSquareRowTable.r3.form),(173313429293642658091500,NonzeroSquareRowTable.r5.form),(931702829989899365094826967040,NonzeroSquareRowTable.r6.form),(27641781074352718127810215936,NonzeroSquareRowTable.r10.form),(-624241881567302708027642,NonzeroSquareRowTable.r11.form),(-179971351825109788728122,NonzeroSquareRowTable.r12.form),(282681911586108752532048,NonzeroSquareRowTable.r13.form),(-86656797289183245762560,NonzeroSquareRowTable.r14.form),(235956984633081028845424,NonzeroSquareRowTable.r15.form),(264144752381212541210086,NonzeroSquareRowTable.r16.form),(365348169693790080,NonzeroSquareRowTable.r17.form),(54616632782349553374836,NonzeroSquareRowTable.r20.form),(78629792089732511666662,NonzeroSquareRowTable.r21.form),(54616632782349553374836,NonzeroSquareRowTable.r22.form),(-13180628335167273582368,NonzeroSquareRowTable.r23.form),(51355279880499481901963,NonzeroSquareRowTable.r25.form),(-48026318614765916583652,NonzeroSquareRowTable.r26.form),(38630396032055412462098,NonzeroSquareRowTable.r27.form),(51355279880499481901963,NonzeroSquareRowTable.r28.form),(51355279880499481901963,NonzeroSquareRowTable.r29.form),(96052637229531833167304,NonzeroSquareRowTable.r30.form),(51355279880499481901963,NonzeroSquareRowTable.r31.form),(24013159307382958291826,NonzeroSquareRowTable.r34.form),(86656714646821329045750,NonzeroSquareRowTable.r35.form),(77594568,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 1299923113666412134677937575 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,52315786176102458720256),(1,17438595392034152906752),(2,26157893088051229360128),(3,26157893088051229360128),(6,67736548296485664456704),(7,7699946894832177250304),(8,48992691068597069414400),(9,4359648848008538226688),(11,-57245414005559980),(12,-28617731605021780),(13,18215315767084930),(15,20788425674479190),(17,23542122800),(20,2078842567447919),(21,2078842567447919),(22,2078842567447919),(23,-4157685134895838),(24,-8315370269791676),(25,8315370269791676),(27,4157685134895838),(28,8315370269791676),(29,8315370269791676),(32,8315370269791676),(36,4157685134895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(52315786176102458720256,NonzeroSquareRowTable.r0.form),(17438595392034152906752,NonzeroSquareRowTable.r1.form),(26157893088051229360128,NonzeroSquareRowTable.r2.form),(26157893088051229360128,NonzeroSquareRowTable.r3.form),(67736548296485664456704,NonzeroSquareRowTable.r6.form),(7699946894832177250304,NonzeroSquareRowTable.r7.form),(48992691068597069414400,NonzeroSquareRowTable.r8.form),(4359648848008538226688,NonzeroSquareRowTable.r9.form),(-57245414005559980,NonzeroSquareRowTable.r11.form),(-28617731605021780,NonzeroSquareRowTable.r12.form),(18215315767084930,NonzeroSquareRowTable.r13.form),(20788425674479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(2078842567447919,NonzeroSquareRowTable.r20.form),(2078842567447919,NonzeroSquareRowTable.r21.form),(2078842567447919,NonzeroSquareRowTable.r22.form),(-4157685134895838,NonzeroSquareRowTable.r23.form),(-8315370269791676,NonzeroSquareRowTable.r24.form),(8315370269791676,NonzeroSquareRowTable.r25.form),(4157685134895838,NonzeroSquareRowTable.r27.form),(8315370269791676,NonzeroSquareRowTable.r28.form),(8315370269791676,NonzeroSquareRowTable.r29.form),(8315370269791676,NonzeroSquareRowTable.r32.form),(4157685134895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 2948069338465672283070 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,23866732565837231927605592064),(1,3977788760972871987934265344),(5,29441713928387898508800),(6,138496358507065932425786818560),(10,15911155043891487951737061376),(11,-77420754944278318573662),(12,-11380544932287803615382),(13,15174059909717071487176),(14,-14720871003110540050432),(15,33235228905817166380594),(16,54636709933823406913030),(17,8948794902990400668202),(18,8948740594481870797082),(20,20184527957576289945703),(21,9257185970811608563097),(22,9257185970811608563097),(23,-7587029954858535743588),(25,1896757488714633935897),(26,-10927341986764681382606),(27,3793514977429267871794),(28,1896757488714633935897),(29,1896757488714633935897),(30,21854683973529362765212),(31,1896757488714633935897),(35,14720856964193949254400),(37,10927341986764681382606),(39,11534327)]
private def b0wq : List (ℤ × Form) := [(23866732565837231927605592064,NonzeroSquareRowTable.r0.form),(3977788760972871987934265344,NonzeroSquareRowTable.r1.form),(29441713928387898508800,NonzeroSquareRowTable.r5.form),(138496358507065932425786818560,NonzeroSquareRowTable.r6.form),(15911155043891487951737061376,NonzeroSquareRowTable.r10.form),(-77420754944278318573662,NonzeroSquareRowTable.r11.form),(-11380544932287803615382,NonzeroSquareRowTable.r12.form),(15174059909717071487176,NonzeroSquareRowTable.r13.form),(-14720871003110540050432,NonzeroSquareRowTable.r14.form),(33235228905817166380594,NonzeroSquareRowTable.r15.form),(54636709933823406913030,NonzeroSquareRowTable.r16.form),(8948794902990400668202,NonzeroSquareRowTable.r17.form),(8948740594481870797082,NonzeroSquareRowTable.r18.form),(20184527957576289945703,NonzeroSquareRowTable.r20.form),(9257185970811608563097,NonzeroSquareRowTable.r21.form),(9257185970811608563097,NonzeroSquareRowTable.r22.form),(-7587029954858535743588,NonzeroSquareRowTable.r23.form),(1896757488714633935897,NonzeroSquareRowTable.r25.form),(-10927341986764681382606,NonzeroSquareRowTable.r26.form),(3793514977429267871794,NonzeroSquareRowTable.r27.form),(1896757488714633935897,NonzeroSquareRowTable.r28.form),(1896757488714633935897,NonzeroSquareRowTable.r29.form),(21854683973529362765212,NonzeroSquareRowTable.r30.form),(1896757488714633935897,NonzeroSquareRowTable.r31.form),(14720856964193949254400,NonzeroSquareRowTable.r35.form),(10927341986764681382606,NonzeroSquareRowTable.r37.form),(11534327,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 1623969291931254698042005731 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,52315786176102458720256),(1,17438595392034152906752),(2,26157893088051229360128),(3,26157893088051229360128),(6,67736548296485664456704),(7,7699946894832177250304),(8,48992691068597069414400),(9,4359648848008538226688),(11,-57245414005559980),(12,-28617731605021780),(13,18215315767084930),(15,20788425674479190),(17,23542122800),(20,2078842567447919),(21,2078842567447919),(22,2078842567447919),(23,-4157685134895838),(24,-8315370269791676),(25,8315370269791676),(27,4157685134895838),(28,8315370269791676),(29,8315370269791676),(32,8315370269791676),(36,4157685134895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(52315786176102458720256,NonzeroSquareRowTable.r0.form),(17438595392034152906752,NonzeroSquareRowTable.r1.form),(26157893088051229360128,NonzeroSquareRowTable.r2.form),(26157893088051229360128,NonzeroSquareRowTable.r3.form),(67736548296485664456704,NonzeroSquareRowTable.r6.form),(7699946894832177250304,NonzeroSquareRowTable.r7.form),(48992691068597069414400,NonzeroSquareRowTable.r8.form),(4359648848008538226688,NonzeroSquareRowTable.r9.form),(-57245414005559980,NonzeroSquareRowTable.r11.form),(-28617731605021780,NonzeroSquareRowTable.r12.form),(18215315767084930,NonzeroSquareRowTable.r13.form),(20788425674479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(2078842567447919,NonzeroSquareRowTable.r20.form),(2078842567447919,NonzeroSquareRowTable.r21.form),(2078842567447919,NonzeroSquareRowTable.r22.form),(-4157685134895838,NonzeroSquareRowTable.r23.form),(-8315370269791676,NonzeroSquareRowTable.r24.form),(8315370269791676,NonzeroSquareRowTable.r25.form),(4157685134895838,NonzeroSquareRowTable.r27.form),(8315370269791676,NonzeroSquareRowTable.r28.form),(8315370269791676,NonzeroSquareRowTable.r29.form),(8315370269791676,NonzeroSquareRowTable.r32.form),(4157685134895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 2948069338465672283070 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,94352529539387063463804141568),(1,26923523276399934509311590400),(2,33594305059506271796032700416),(3,33594305059506271796032700416),(5,43328449419848929389900),(6,232925682991669242433823047680),(10,6911177927080922649148260352),(11,-156058412805107262562574),(12,-44990792054837733966734),(13,70667064710706201783384),(14,-21664245370558858919936),(15,58989191624553478274896),(16,66038307557419073909494),(17,176578926001882560),(20,13654718231732547324146),(21,19658200736952463134100),(22,13654718231732547324146),(23,-3295506442585431408476),(25,12838136327934233908325),(26,-12006965010439831619908),(27,9657259699484633075042),(28,12838136327934233908325),(29,12838136327934233908325),(30,24013930020879663239816),(31,12838136327934233908325),(34,6003482505219915809954),(35,21664224709924464694950),(40,19398642)]
private def b0wq : List (ℤ × Form) := [(94352529539387063463804141568,NonzeroSquareRowTable.r0.form),(26923523276399934509311590400,NonzeroSquareRowTable.r1.form),(33594305059506271796032700416,NonzeroSquareRowTable.r2.form),(33594305059506271796032700416,NonzeroSquareRowTable.r3.form),(43328449419848929389900,NonzeroSquareRowTable.r5.form),(232925682991669242433823047680,NonzeroSquareRowTable.r6.form),(6911177927080922649148260352,NonzeroSquareRowTable.r10.form),(-156058412805107262562574,NonzeroSquareRowTable.r11.form),(-44990792054837733966734,NonzeroSquareRowTable.r12.form),(70667064710706201783384,NonzeroSquareRowTable.r13.form),(-21664245370558858919936,NonzeroSquareRowTable.r14.form),(58989191624553478274896,NonzeroSquareRowTable.r15.form),(66038307557419073909494,NonzeroSquareRowTable.r16.form),(176578926001882560,NonzeroSquareRowTable.r17.form),(13654718231732547324146,NonzeroSquareRowTable.r20.form),(19658200736952463134100,NonzeroSquareRowTable.r21.form),(13654718231732547324146,NonzeroSquareRowTable.r22.form),(-3295506442585431408476,NonzeroSquareRowTable.r23.form),(12838136327934233908325,NonzeroSquareRowTable.r25.form),(-12006965010439831619908,NonzeroSquareRowTable.r26.form),(9657259699484633075042,NonzeroSquareRowTable.r27.form),(12838136327934233908325,NonzeroSquareRowTable.r28.form),(12838136327934233908325,NonzeroSquareRowTable.r29.form),(24013930020879663239816,NonzeroSquareRowTable.r30.form),(12838136327934233908325,NonzeroSquareRowTable.r31.form),(6003482505219915809954,NonzeroSquareRowTable.r34.form),(21664224709924464694950,NonzeroSquareRowTable.r35.form),(19398642,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 325618048453750852278112017 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,52315780672020390346752),(1,17438593557340130115584),(2,26157890336010195173376),(3,26157890336010195173376),(6,67736587246752694796288),(7,7699992161470631641088),(8,48994526861767108198400),(9,4359648389335032528896),(11,-57245429953943770),(12,-28617750565286170),(13,18214436018435260),(15,20788423487353480),(17,45513218400),(20,2078842348735348),(21,2078842348735348),(22,2078842348735348),(23,-4157684697470696),(24,-8315369394941392),(25,8315369394941392),(27,4157684697470696),(28,8315369394941392),(29,8315369394941392),(32,8315369394941392),(36,4157684697470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(52315780672020390346752,NonzeroSquareRowTable.r0.form),(17438593557340130115584,NonzeroSquareRowTable.r1.form),(26157890336010195173376,NonzeroSquareRowTable.r2.form),(26157890336010195173376,NonzeroSquareRowTable.r3.form),(67736587246752694796288,NonzeroSquareRowTable.r6.form),(7699992161470631641088,NonzeroSquareRowTable.r7.form),(48994526861767108198400,NonzeroSquareRowTable.r8.form),(4359648389335032528896,NonzeroSquareRowTable.r9.form),(-57245429953943770,NonzeroSquareRowTable.r11.form),(-28617750565286170,NonzeroSquareRowTable.r12.form),(18214436018435260,NonzeroSquareRowTable.r13.form),(20788423487353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(2078842348735348,NonzeroSquareRowTable.r20.form),(2078842348735348,NonzeroSquareRowTable.r21.form),(2078842348735348,NonzeroSquareRowTable.r22.form),(-4157684697470696,NonzeroSquareRowTable.r23.form),(-8315369394941392,NonzeroSquareRowTable.r24.form),(8315369394941392,NonzeroSquareRowTable.r25.form),(4157684697470696,NonzeroSquareRowTable.r27.form),(8315369394941392,NonzeroSquareRowTable.r28.form),(8315369394941392,NonzeroSquareRowTable.r29.form),(8315369394941392,NonzeroSquareRowTable.r32.form),(4157684697470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 2948220233028111649670 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,23866643087965624839381712896),(1,3977773847994270806563618816),(5,29441720046199318515900),(6,138496343936047240733345710080),(10,15911095391977083226254475264),(11,-77420705329901154314388),(12,-11380502265913784427348),(13,15174003021218379236464),(14,-14720874062019167256576),(15,33235220801503913325016),(16,54636796338975322244170),(17,8948188062943331002540),(18,8948083070074561399180),(20,20184539656997191482367),(21,9257180389202127033533),(22,9257180389202127033533),(23,-7587001510609189618232),(25,1896750377652297404558),(26,-10927359267795064448834),(27,3793500755304594809116),(28,1896750377652297404558),(29,1896750377652297404558),(30,21854718535590128897668),(31,1896750377652297404558),(35,14720860023099659257950),(37,10927359267795064448834),(40,11534327)]
private def b0wq : List (ℤ × Form) := [(23866643087965624839381712896,NonzeroSquareRowTable.r0.form),(3977773847994270806563618816,NonzeroSquareRowTable.r1.form),(29441720046199318515900,NonzeroSquareRowTable.r5.form),(138496343936047240733345710080,NonzeroSquareRowTable.r6.form),(15911095391977083226254475264,NonzeroSquareRowTable.r10.form),(-77420705329901154314388,NonzeroSquareRowTable.r11.form),(-11380502265913784427348,NonzeroSquareRowTable.r12.form),(15174003021218379236464,NonzeroSquareRowTable.r13.form),(-14720874062019167256576,NonzeroSquareRowTable.r14.form),(33235220801503913325016,NonzeroSquareRowTable.r15.form),(54636796338975322244170,NonzeroSquareRowTable.r16.form),(8948188062943331002540,NonzeroSquareRowTable.r17.form),(8948083070074561399180,NonzeroSquareRowTable.r18.form),(20184539656997191482367,NonzeroSquareRowTable.r20.form),(9257180389202127033533,NonzeroSquareRowTable.r21.form),(9257180389202127033533,NonzeroSquareRowTable.r22.form),(-7587001510609189618232,NonzeroSquareRowTable.r23.form),(1896750377652297404558,NonzeroSquareRowTable.r25.form),(-10927359267795064448834,NonzeroSquareRowTable.r26.form),(3793500755304594809116,NonzeroSquareRowTable.r27.form),(1896750377652297404558,NonzeroSquareRowTable.r28.form),(1896750377652297404558,NonzeroSquareRowTable.r29.form),(21854718535590128897668,NonzeroSquareRowTable.r30.form),(1896750377652297404558,NonzeroSquareRowTable.r31.form),(14720860023099659257950,NonzeroSquareRowTable.r35.form),(10927359267795064448834,NonzeroSquareRowTable.r37.form),(11534327,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 1624359300178546393712187214 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,52315780672020390346752),(1,17438593557340130115584),(2,26157890336010195173376),(3,26157890336010195173376),(6,67736587246752694796288),(7,7699992161470631641088),(8,48994526861767108198400),(9,4359648389335032528896),(11,-57245429953943770),(12,-28617750565286170),(13,18214436018435260),(15,20788423487353480),(17,45513218400),(20,2078842348735348),(21,2078842348735348),(22,2078842348735348),(23,-4157684697470696),(24,-8315369394941392),(25,8315369394941392),(27,4157684697470696),(28,8315369394941392),(29,8315369394941392),(32,8315369394941392),(36,4157684697470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(52315780672020390346752,NonzeroSquareRowTable.r0.form),(17438593557340130115584,NonzeroSquareRowTable.r1.form),(26157890336010195173376,NonzeroSquareRowTable.r2.form),(26157890336010195173376,NonzeroSquareRowTable.r3.form),(67736587246752694796288,NonzeroSquareRowTable.r6.form),(7699992161470631641088,NonzeroSquareRowTable.r7.form),(48994526861767108198400,NonzeroSquareRowTable.r8.form),(4359648389335032528896,NonzeroSquareRowTable.r9.form),(-57245429953943770,NonzeroSquareRowTable.r11.form),(-28617750565286170,NonzeroSquareRowTable.r12.form),(18214436018435260,NonzeroSquareRowTable.r13.form),(20788423487353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(2078842348735348,NonzeroSquareRowTable.r20.form),(2078842348735348,NonzeroSquareRowTable.r21.form),(2078842348735348,NonzeroSquareRowTable.r22.form),(-4157684697470696,NonzeroSquareRowTable.r23.form),(-8315369394941392,NonzeroSquareRowTable.r24.form),(8315369394941392,NonzeroSquareRowTable.r25.form),(4157684697470696,NonzeroSquareRowTable.r27.form),(8315369394941392,NonzeroSquareRowTable.r28.form),(8315369394941392,NonzeroSquareRowTable.r29.form),(8315369394941392,NonzeroSquareRowTable.r32.form),(4157684697470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 2948220233028111649670 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,377427280226155359347679428608),(1,107699827855855610567241760768),(2,134385843454489152027885568000),(3,134385843454489152027885568000),(5,173313429203374846092300),(6,931702829504635887890076794880),(10,27641781059954986185310339072),(11,-624241881242175696963194),(12,-179971351731374435113754),(13,282681911438878336182672),(14,-86656797244049296719872),(15,235956984510186191126584),(16,264144752243636858130526),(17,365348169693790080),(20,54616632753903106022900),(21,78629792048779184034766),(22,54616632753903106022900),(23,-13180628328301899998336),(25,51355279853751950534459),(26,-48026318589752156023732),(27,38630396011935267022418),(28,51355279853751950534459),(29,51355279853751950534459),(30,96052637179504312047464),(31,51355279853751950534459),(34,24013159294876078011866),(35,86656714601687423046150),(41,38797284)]
private def b0wq : List (ℤ × Form) := [(377427280226155359347679428608,NonzeroSquareRowTable.r0.form),(107699827855855610567241760768,NonzeroSquareRowTable.r1.form),(134385843454489152027885568000,NonzeroSquareRowTable.r2.form),(134385843454489152027885568000,NonzeroSquareRowTable.r3.form),(173313429203374846092300,NonzeroSquareRowTable.r5.form),(931702829504635887890076794880,NonzeroSquareRowTable.r6.form),(27641781059954986185310339072,NonzeroSquareRowTable.r10.form),(-624241881242175696963194,NonzeroSquareRowTable.r11.form),(-179971351731374435113754,NonzeroSquareRowTable.r12.form),(282681911438878336182672,NonzeroSquareRowTable.r13.form),(-86656797244049296719872,NonzeroSquareRowTable.r14.form),(235956984510186191126584,NonzeroSquareRowTable.r15.form),(264144752243636858130526,NonzeroSquareRowTable.r16.form),(365348169693790080,NonzeroSquareRowTable.r17.form),(54616632753903106022900,NonzeroSquareRowTable.r20.form),(78629792048779184034766,NonzeroSquareRowTable.r21.form),(54616632753903106022900,NonzeroSquareRowTable.r22.form),(-13180628328301899998336,NonzeroSquareRowTable.r23.form),(51355279853751950534459,NonzeroSquareRowTable.r25.form),(-48026318589752156023732,NonzeroSquareRowTable.r26.form),(38630396011935267022418,NonzeroSquareRowTable.r27.form),(51355279853751950534459,NonzeroSquareRowTable.r28.form),(51355279853751950534459,NonzeroSquareRowTable.r29.form),(96052637179504312047464,NonzeroSquareRowTable.r30.form),(51355279853751950534459,NonzeroSquareRowTable.r31.form),(24013159294876078011866,NonzeroSquareRowTable.r34.form),(86656714601687423046150,NonzeroSquareRowTable.r35.form),(38797284,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 1299923112986857483381551999 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,104631572297709055377408),(1,34877190765903018459136),(2,52315786148854527688704),(3,52315786148854527688704),(6,135473096522412318523392),(7,15399893781643675041792),(8,97985382086159735193600),(9,8719297691475754614784),(11,-114490827951489150),(12,-57235463180233350),(13,36430631515195540),(15,41576851327303670),(17,47084245600),(20,4157685132730367),(21,4157685132730367),(22,4157685132730367),(23,-8315370265460734),(24,-16630740530921468),(25,16630740530921468),(27,8315370265460734),(28,16630740530921468),(29,16630740530921468),(32,16630740530921468),(36,8315370265460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(104631572297709055377408,NonzeroSquareRowTable.r0.form),(34877190765903018459136,NonzeroSquareRowTable.r1.form),(52315786148854527688704,NonzeroSquareRowTable.r2.form),(52315786148854527688704,NonzeroSquareRowTable.r3.form),(135473096522412318523392,NonzeroSquareRowTable.r6.form),(15399893781643675041792,NonzeroSquareRowTable.r7.form),(97985382086159735193600,NonzeroSquareRowTable.r8.form),(8719297691475754614784,NonzeroSquareRowTable.r9.form),(-114490827951489150,NonzeroSquareRowTable.r11.form),(-57235463180233350,NonzeroSquareRowTable.r12.form),(36430631515195540,NonzeroSquareRowTable.r13.form),(41576851327303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(4157685132730367,NonzeroSquareRowTable.r20.form),(4157685132730367,NonzeroSquareRowTable.r21.form),(4157685132730367,NonzeroSquareRowTable.r22.form),(-8315370265460734,NonzeroSquareRowTable.r23.form),(-16630740530921468,NonzeroSquareRowTable.r24.form),(16630740530921468,NonzeroSquareRowTable.r25.form),(8315370265460734,NonzeroSquareRowTable.r27.form),(16630740530921468,NonzeroSquareRowTable.r28.form),(16630740530921468,NonzeroSquareRowTable.r29.form),(16630740530921468,NonzeroSquareRowTable.r32.form),(8315370265460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 5896138673860100530340 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,143200395320438740516538941440),(1,23866732553406456752756490240),(5,176650283478321691820100),(6,830978150609593059157915729920),(10,95466930213625827011025960960),(11,-464524529423728847348430),(12,-68283269558162088640470),(13,91044359410882784853960),(14,-88325225972660346814464),(15,199411373331042388033590),(16,327820259432200748482800),(17,53692769389977749735716),(18,53692443538926570508996),(20,121107167682380920758330),(21,55543115795940771061770),(22,55543115795940771061770),(23,-45522179705441392426980),(25,11380544926360348106745),(26,-65564051886440149696560),(27,22761089852720696213490),(28,11380544926360348106745),(29,11380544926360348106745),(30,131128103772880299393120),(31,11380544926360348106745),(35,88325141739160845910050),(37,65564051886440149696560),(41,34602981)]
private def b0wq : List (ℤ × Form) := [(143200395320438740516538941440,NonzeroSquareRowTable.r0.form),(23866732553406456752756490240,NonzeroSquareRowTable.r1.form),(176650283478321691820100,NonzeroSquareRowTable.r5.form),(830978150609593059157915729920,NonzeroSquareRowTable.r6.form),(95466930213625827011025960960,NonzeroSquareRowTable.r10.form),(-464524529423728847348430,NonzeroSquareRowTable.r11.form),(-68283269558162088640470,NonzeroSquareRowTable.r12.form),(91044359410882784853960,NonzeroSquareRowTable.r13.form),(-88325225972660346814464,NonzeroSquareRowTable.r14.form),(199411373331042388033590,NonzeroSquareRowTable.r15.form),(327820259432200748482800,NonzeroSquareRowTable.r16.form),(53692769389977749735716,NonzeroSquareRowTable.r17.form),(53692443538926570508996,NonzeroSquareRowTable.r18.form),(121107167682380920758330,NonzeroSquareRowTable.r20.form),(55543115795940771061770,NonzeroSquareRowTable.r21.form),(55543115795940771061770,NonzeroSquareRowTable.r22.form),(-45522179705441392426980,NonzeroSquareRowTable.r23.form),(11380544926360348106745,NonzeroSquareRowTable.r25.form),(-65564051886440149696560,NonzeroSquareRowTable.r26.form),(22761089852720696213490,NonzeroSquareRowTable.r27.form),(11380544926360348106745,NonzeroSquareRowTable.r28.form),(11380544926360348106745,NonzeroSquareRowTable.r29.form),(131128103772880299393120,NonzeroSquareRowTable.r30.form),(11380544926360348106745,NonzeroSquareRowTable.r31.form),(88325141739160845910050,NonzeroSquareRowTable.r35.form),(65564051886440149696560,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 9743815746510382906768286955 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,104631572297709055377408),(1,34877190765903018459136),(2,52315786148854527688704),(3,52315786148854527688704),(6,135473096522412318523392),(7,15399893781643675041792),(8,97985382086159735193600),(9,8719297691475754614784),(11,-114490827951489150),(12,-57235463180233350),(13,36430631515195540),(15,41576851327303670),(17,47084245600),(20,4157685132730367),(21,4157685132730367),(22,4157685132730367),(23,-8315370265460734),(24,-16630740530921468),(25,16630740530921468),(27,8315370265460734),(28,16630740530921468),(29,16630740530921468),(32,16630740530921468),(36,8315370265460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(104631572297709055377408,NonzeroSquareRowTable.r0.form),(34877190765903018459136,NonzeroSquareRowTable.r1.form),(52315786148854527688704,NonzeroSquareRowTable.r2.form),(52315786148854527688704,NonzeroSquareRowTable.r3.form),(135473096522412318523392,NonzeroSquareRowTable.r6.form),(15399893781643675041792,NonzeroSquareRowTable.r7.form),(97985382086159735193600,NonzeroSquareRowTable.r8.form),(8719297691475754614784,NonzeroSquareRowTable.r9.form),(-114490827951489150,NonzeroSquareRowTable.r11.form),(-57235463180233350,NonzeroSquareRowTable.r12.form),(36430631515195540,NonzeroSquareRowTable.r13.form),(41576851327303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(4157685132730367,NonzeroSquareRowTable.r20.form),(4157685132730367,NonzeroSquareRowTable.r21.form),(4157685132730367,NonzeroSquareRowTable.r22.form),(-8315370265460734,NonzeroSquareRowTable.r23.form),(-16630740530921468,NonzeroSquareRowTable.r24.form),(16630740530921468,NonzeroSquareRowTable.r25.form),(8315370265460734,NonzeroSquareRowTable.r27.form),(16630740530921468,NonzeroSquareRowTable.r28.form),(16630740530921468,NonzeroSquareRowTable.r29.form),(16630740530921468,NonzeroSquareRowTable.r32.form),(8315370265460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 5896138673860100530340 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,94352529490242742388034371584),(1,26923523262376524783705653248),(2,33594305042008203157099773952),(3,33594305042008203157099773952),(5,43328449397281976390100),(6,232925682870353373132635504640),(10,6911177923481489663523291136),(11,-156058412723825509796462),(12,-44990792031403895563142),(13,70667064673898597696040),(14,-21664245359275371659264),(15,58989191593829768845186),(16,66038307523025153139604),(17,176578926001882560),(20,13654718224620935486162),(21,19658200726714131226126),(22,13654718224620935486162),(23,-3295506440869088012468),(25,12838136321247351066449),(26,-12006965004186391479928),(27,9657259694454596715122),(28,12838136321247351066449),(29,12838136321247351066449),(30,24013930008372782959856),(31,12838136321247351066449),(34,6003482502093195739964),(35,21664224698640988195050),(42,9699321)]
private def b0wq : List (ℤ × Form) := [(94352529490242742388034371584,NonzeroSquareRowTable.r0.form),(26923523262376524783705653248,NonzeroSquareRowTable.r1.form),(33594305042008203157099773952,NonzeroSquareRowTable.r2.form),(33594305042008203157099773952,NonzeroSquareRowTable.r3.form),(43328449397281976390100,NonzeroSquareRowTable.r5.form),(232925682870353373132635504640,NonzeroSquareRowTable.r6.form),(6911177923481489663523291136,NonzeroSquareRowTable.r10.form),(-156058412723825509796462,NonzeroSquareRowTable.r11.form),(-44990792031403895563142,NonzeroSquareRowTable.r12.form),(70667064673898597696040,NonzeroSquareRowTable.r13.form),(-21664245359275371659264,NonzeroSquareRowTable.r14.form),(58989191593829768845186,NonzeroSquareRowTable.r15.form),(66038307523025153139604,NonzeroSquareRowTable.r16.form),(176578926001882560,NonzeroSquareRowTable.r17.form),(13654718224620935486162,NonzeroSquareRowTable.r20.form),(19658200726714131226126,NonzeroSquareRowTable.r21.form),(13654718224620935486162,NonzeroSquareRowTable.r22.form),(-3295506440869088012468,NonzeroSquareRowTable.r23.form),(12838136321247351066449,NonzeroSquareRowTable.r25.form),(-12006965004186391479928,NonzeroSquareRowTable.r26.form),(9657259694454596715122,NonzeroSquareRowTable.r27.form),(12838136321247351066449,NonzeroSquareRowTable.r28.form),(12838136321247351066449,NonzeroSquareRowTable.r29.form),(24013930008372782959856,NonzeroSquareRowTable.r30.form),(12838136321247351066449,NonzeroSquareRowTable.r31.form),(6003482502093195739964,NonzeroSquareRowTable.r34.form),(21664224698640988195050,NonzeroSquareRowTable.r35.form),(9699321,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 325618048283862189454015623 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,20926312257908983726080),(1,6975437419302994575360),(2,10463156128954491863040),(3,10463156128954491863040),(6,27094634884589275840512),(7,3079996862984116764672),(8,19597810734499962552320),(9,1743859354825748643840),(11,-22898171969651346),(12,-11447100220152426),(13,7285774403579240),(15,8315369390610450),(17,18205287360),(20,831536939061045),(21,831536939061045),(22,831536939061045),(23,-1663073878122090),(24,-3326147756244180),(25,3326147756244180),(27,1663073878122090),(28,3326147756244180),(29,3326147756244180),(32,3326147756244180),(36,1663073878122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(20926312257908983726080,NonzeroSquareRowTable.r0.form),(6975437419302994575360,NonzeroSquareRowTable.r1.form),(10463156128954491863040,NonzeroSquareRowTable.r2.form),(10463156128954491863040,NonzeroSquareRowTable.r3.form),(27094634884589275840512,NonzeroSquareRowTable.r6.form),(3079996862984116764672,NonzeroSquareRowTable.r7.form),(19597810734499962552320,NonzeroSquareRowTable.r8.form),(1743859354825748643840,NonzeroSquareRowTable.r9.form),(-22898171969651346,NonzeroSquareRowTable.r11.form),(-11447100220152426,NonzeroSquareRowTable.r12.form),(7285774403579240,NonzeroSquareRowTable.r13.form),(8315369390610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(831536939061045,NonzeroSquareRowTable.r20.form),(831536939061045,NonzeroSquareRowTable.r21.form),(831536939061045,NonzeroSquareRowTable.r22.form),(-1663073878122090,NonzeroSquareRowTable.r23.form),(-3326147756244180,NonzeroSquareRowTable.r24.form),(3326147756244180,NonzeroSquareRowTable.r25.form),(1663073878122090,NonzeroSquareRowTable.r27.form),(3326147756244180,NonzeroSquareRowTable.r28.form),(3326147756244180,NonzeroSquareRowTable.r29.form),(3326147756244180,NonzeroSquareRowTable.r32.form),(1663073878122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 1179288092596995852708 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,143199858453209097987195666432),(1,23866643075534849664532611072),(5,176650320185190211862700),(6,830978063183480909003269079040),(10,95466572302139398658130444288),(11,-464524231737465861792786),(12,-68283013559917973512266),(13,91044018079890631349688),(14,-88325244326112110051328),(15,199411324705162869700122),(16,327820777863112240469640),(17,53689128349695331741744),(18,53688498392482714121584),(20,121107237878906329978314),(21,55543082306283881884386),(22,55543082306283881884386),(23,-45522009039945315674844),(25,11380502259986328918711),(26,-65564155572622448093928),(27,22761004519972657837422),(28,11380502259986328918711),(29,11380502259986328918711),(30,131128311145244896187856),(31,11380502259986328918711),(35,88325160092595105931350),(37,65564155572622448093928),(42,34602981)]
private def b0wq : List (ℤ × Form) := [(143199858453209097987195666432,NonzeroSquareRowTable.r0.form),(23866643075534849664532611072,NonzeroSquareRowTable.r1.form),(176650320185190211862700,NonzeroSquareRowTable.r5.form),(830978063183480909003269079040,NonzeroSquareRowTable.r6.form),(95466572302139398658130444288,NonzeroSquareRowTable.r10.form),(-464524231737465861792786,NonzeroSquareRowTable.r11.form),(-68283013559917973512266,NonzeroSquareRowTable.r12.form),(91044018079890631349688,NonzeroSquareRowTable.r13.form),(-88325244326112110051328,NonzeroSquareRowTable.r14.form),(199411324705162869700122,NonzeroSquareRowTable.r15.form),(327820777863112240469640,NonzeroSquareRowTable.r16.form),(53689128349695331741744,NonzeroSquareRowTable.r17.form),(53688498392482714121584,NonzeroSquareRowTable.r18.form),(121107237878906329978314,NonzeroSquareRowTable.r20.form),(55543082306283881884386,NonzeroSquareRowTable.r21.form),(55543082306283881884386,NonzeroSquareRowTable.r22.form),(-45522009039945315674844,NonzeroSquareRowTable.r23.form),(11380502259986328918711,NonzeroSquareRowTable.r25.form),(-65564155572622448093928,NonzeroSquareRowTable.r26.form),(22761004519972657837422,NonzeroSquareRowTable.r27.form),(11380502259986328918711,NonzeroSquareRowTable.r28.form),(11380502259986328918711,NonzeroSquareRowTable.r29.form),(131128311145244896187856,NonzeroSquareRowTable.r30.form),(11380502259986328918711,NonzeroSquareRowTable.r31.form),(88325160092595105931350,NonzeroSquareRowTable.r35.form),(65564155572622448093928,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 9746155795994133080789375853 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,20926312257908983726080),(1,6975437419302994575360),(2,10463156128954491863040),(3,10463156128954491863040),(6,27094634884589275840512),(7,3079996862984116764672),(8,19597810734499962552320),(9,1743859354825748643840),(11,-22898171969651346),(12,-11447100220152426),(13,7285774403579240),(15,8315369390610450),(17,18205287360),(20,831536939061045),(21,831536939061045),(22,831536939061045),(23,-1663073878122090),(24,-3326147756244180),(25,3326147756244180),(27,1663073878122090),(28,3326147756244180),(29,3326147756244180),(32,3326147756244180),(36,1663073878122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(20926312257908983726080,NonzeroSquareRowTable.r0.form),(6975437419302994575360,NonzeroSquareRowTable.r1.form),(10463156128954491863040,NonzeroSquareRowTable.r2.form),(10463156128954491863040,NonzeroSquareRowTable.r3.form),(27094634884589275840512,NonzeroSquareRowTable.r6.form),(3079996862984116764672,NonzeroSquareRowTable.r7.form),(19597810734499962552320,NonzeroSquareRowTable.r8.form),(1743859354825748643840,NonzeroSquareRowTable.r9.form),(-22898171969651346,NonzeroSquareRowTable.r11.form),(-11447100220152426,NonzeroSquareRowTable.r12.form),(7285774403579240,NonzeroSquareRowTable.r13.form),(8315369390610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(831536939061045,NonzeroSquareRowTable.r20.form),(831536939061045,NonzeroSquareRowTable.r21.form),(831536939061045,NonzeroSquareRowTable.r22.form),(-1663073878122090,NonzeroSquareRowTable.r23.form),(-3326147756244180,NonzeroSquareRowTable.r24.form),(3326147756244180,NonzeroSquareRowTable.r25.form),(1663073878122090,NonzeroSquareRowTable.r27.form),(3326147756244180,NonzeroSquareRowTable.r28.form),(3326147756244180,NonzeroSquareRowTable.r29.form),(3326147756244180,NonzeroSquareRowTable.r32.form),(1663073878122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 1179288092596995852708 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
