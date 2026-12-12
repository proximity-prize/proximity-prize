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
def r18 : Row := ⟨(n (-59538) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-416044) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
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
def r33 : Row := ⟨(n 208041319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n 213284194 (n (-1) (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r39 : Row := ⟨(n (-23913956653256455561652) (n 4330922814895838 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 0 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r40 : Row := ⟨(n (-23913924207472592325738) (n 4330922377470696 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 0 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r41 : Row := ⟨(n (-47827913282598910807270) (n 8661845625460734 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 0 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r42 : Row := ⟨(n (-47827848391031184335442) (n 8661844750610450 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 0 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
  checked_lin2 rows active0 b0w b0wq 165231719 x hx h (by decide)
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
  checked_lin2 rows active1 b0w b0wq 165231719 x hx h (by decide)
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
  checked_lin2 rows active2 b0w b0wq 165231719 x hx h (by decide)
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
  checked_lin2 rows active3 b0w b0wq 165231719 x hx h (by decide)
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
  checked_lin2 rows active4 b0w b0wq 165231720 x hx h (by decide)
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
  checked_lin2 rows active5 b0w b0wq 165231720 x hx h (by decide)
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
  checked_lin2 rows active6 b0w b0wq 165231720 x hx h (by decide)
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
  checked_lin2 rows active7 b0w b0wq 165231720 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,393153463166978970045638508544),(1,112187319024143149358305509376),(2,139985225488939963052097273856),(3,139985225488939963052097273856),(5,180534854253578658091500),(6,970523908166279378867626967040),(10,28793599629752708276930215936),(11,-650252042452458548027642),(12,-187470180114259228728122),(13,294460344894058832532048),(14,-90267513212598285762560),(15,245788571650588228845424),(16,275150807027577341210086),(17,365348169693790080),(20,56892348570504433374836),(21,81906058300284191666662),(22,56892348570504433374836),(23,-13729858221889833582368),(25,53495082389899801901963),(26,-50027419459559516583652),(27,40240007667229812462098),(28,53495082389899801901963),(29,53495082389899801901963),(30,100054838919119033167304),(31,53495082389899801901963),(34,25013709729779758291826),(35,90267427126789329045750),(39,77594568)]
private def b0wq : List (ℤ × Form) := [(393153463166978970045638508544,NonzeroSquareRowTable.r0.form),(112187319024143149358305509376,NonzeroSquareRowTable.r1.form),(139985225488939963052097273856,NonzeroSquareRowTable.r2.form),(139985225488939963052097273856,NonzeroSquareRowTable.r3.form),(180534854253578658091500,NonzeroSquareRowTable.r5.form),(970523908166279378867626967040,NonzeroSquareRowTable.r6.form),(28793599629752708276930215936,NonzeroSquareRowTable.r10.form),(-650252042452458548027642,NonzeroSquareRowTable.r11.form),(-187470180114259228728122,NonzeroSquareRowTable.r12.form),(294460344894058832532048,NonzeroSquareRowTable.r13.form),(-90267513212598285762560,NonzeroSquareRowTable.r14.form),(245788571650588228845424,NonzeroSquareRowTable.r15.form),(275150807027577341210086,NonzeroSquareRowTable.r16.form),(365348169693790080,NonzeroSquareRowTable.r17.form),(56892348570504433374836,NonzeroSquareRowTable.r20.form),(81906058300284191666662,NonzeroSquareRowTable.r21.form),(56892348570504433374836,NonzeroSquareRowTable.r22.form),(-13729858221889833582368,NonzeroSquareRowTable.r23.form),(53495082389899801901963,NonzeroSquareRowTable.r25.form),(-50027419459559516583652,NonzeroSquareRowTable.r26.form),(40240007667229812462098,NonzeroSquareRowTable.r27.form),(53495082389899801901963,NonzeroSquareRowTable.r28.form),(53495082389899801901963,NonzeroSquareRowTable.r29.form),(100054838919119033167304,NonzeroSquareRowTable.r30.form),(53495082389899801901963,NonzeroSquareRowTable.r31.form),(25013709729779758291826,NonzeroSquareRowTable.r34.form),(90267427126789329045750,NonzeroSquareRowTable.r35.form),(77594568,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 956545335122959431485617575 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,54495620658626618720256),(1,18165206886208872906752),(2,27247810329313309360128),(3,27247810329313309360128),(6,70558908712086304456704),(7,8020774073184817250304),(8,51034067214005069414400),(9,4541301721552218226688),(11,-59630646405559980),(12,-29810140005021780),(13,18974288567084930),(15,21654614074479190),(17,23542122800),(20,2165461407447919),(21,2165461407447919),(22,2165461407447919),(23,-4330922814895838),(24,-8661845629791676),(25,8661845629791676),(27,4330922814895838),(28,8661845629791676),(29,8661845629791676),(32,8661845629791676),(36,4330922814895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(54495620658626618720256,NonzeroSquareRowTable.r0.form),(18165206886208872906752,NonzeroSquareRowTable.r1.form),(27247810329313309360128,NonzeroSquareRowTable.r2.form),(27247810329313309360128,NonzeroSquareRowTable.r3.form),(70558908712086304456704,NonzeroSquareRowTable.r6.form),(8020774073184817250304,NonzeroSquareRowTable.r7.form),(51034067214005069414400,NonzeroSquareRowTable.r8.form),(4541301721552218226688,NonzeroSquareRowTable.r9.form),(-59630646405559980,NonzeroSquareRowTable.r11.form),(-29810140005021780,NonzeroSquareRowTable.r12.form),(18974288567084930,NonzeroSquareRowTable.r13.form),(21654614074479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(2165461407447919,NonzeroSquareRowTable.r20.form),(2165461407447919,NonzeroSquareRowTable.r21.form),(2165461407447919,NonzeroSquareRowTable.r22.form),(-4330922814895838,NonzeroSquareRowTable.r23.form),(-8661845629791676,NonzeroSquareRowTable.r24.form),(8661845629791676,NonzeroSquareRowTable.r25.form),(4330922814895838,NonzeroSquareRowTable.r27.form),(8661845629791676,NonzeroSquareRowTable.r28.form),(8661845629791676,NonzeroSquareRowTable.r29.form),(8661845629791676,NonzeroSquareRowTable.r32.form),(4330922814895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 3045289589939761083070 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,74583583739475480220576776192),(1,12430597289912580036762796032),(5,92005369754471695526400),(6,432801176937070004534960455680),(10,49722389159650320147051184128),(11,-241939907396576635720986),(12,-35564224118936290846146),(13,47418965491915054461528),(14,-46002728748856740151296),(15,103860111127450459141782),(16,170739717521285420739090),(17,27964970879911042004606),(18,27964807954385452391246),(20,63076656629364389837109),(21,28928713125107305689291),(22,28928713125107305689291),(23,-23709482745957527230764),(25,5927370686489381807691),(26,-34147943504257084147818),(27,11854741372978763615382),(28,5927370686489381807691),(29,5927370686489381807691),(30,68295887008514168295636),(31,5927370686489381807691),(35,46002684877235847763200),(37,34147943504257084147818),(39,34602981)]
private def b0wq : List (ℤ × Form) := [(74583583739475480220576776192,NonzeroSquareRowTable.r0.form),(12430597289912580036762796032,NonzeroSquareRowTable.r1.form),(92005369754471695526400,NonzeroSquareRowTable.r5.form),(432801176937070004534960455680,NonzeroSquareRowTable.r6.form),(49722389159650320147051184128,NonzeroSquareRowTable.r10.form),(-241939907396576635720986,NonzeroSquareRowTable.r11.form),(-35564224118936290846146,NonzeroSquareRowTable.r12.form),(47418965491915054461528,NonzeroSquareRowTable.r13.form),(-46002728748856740151296,NonzeroSquareRowTable.r14.form),(103860111127450459141782,NonzeroSquareRowTable.r15.form),(170739717521285420739090,NonzeroSquareRowTable.r16.form),(27964970879911042004606,NonzeroSquareRowTable.r17.form),(27964807954385452391246,NonzeroSquareRowTable.r18.form),(63076656629364389837109,NonzeroSquareRowTable.r20.form),(28928713125107305689291,NonzeroSquareRowTable.r21.form),(28928713125107305689291,NonzeroSquareRowTable.r22.form),(-23709482745957527230764,NonzeroSquareRowTable.r23.form),(5927370686489381807691,NonzeroSquareRowTable.r25.form),(-34147943504257084147818,NonzeroSquareRowTable.r26.form),(11854741372978763615382,NonzeroSquareRowTable.r27.form),(5927370686489381807691,NonzeroSquareRowTable.r28.form),(5927370686489381807691,NonzeroSquareRowTable.r29.form),(68295887008514168295636,NonzeroSquareRowTable.r30.form),(5927370686489381807691,NonzeroSquareRowTable.r31.form),(46002684877235847763200,NonzeroSquareRowTable.r35.form),(34147943504257084147818,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 4788895024503880941811412745 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,54495620658626618720256),(1,18165206886208872906752),(2,27247810329313309360128),(3,27247810329313309360128),(6,70558908712086304456704),(7,8020774073184817250304),(8,51034067214005069414400),(9,4541301721552218226688),(11,-59630646405559980),(12,-29810140005021780),(13,18974288567084930),(15,21654614074479190),(17,23542122800),(20,2165461407447919),(21,2165461407447919),(22,2165461407447919),(23,-4330922814895838),(24,-8661845629791676),(25,8661845629791676),(27,4330922814895838),(28,8661845629791676),(29,8661845629791676),(32,8661845629791676),(36,4330922814895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(54495620658626618720256,NonzeroSquareRowTable.r0.form),(18165206886208872906752,NonzeroSquareRowTable.r1.form),(27247810329313309360128,NonzeroSquareRowTable.r2.form),(27247810329313309360128,NonzeroSquareRowTable.r3.form),(70558908712086304456704,NonzeroSquareRowTable.r6.form),(8020774073184817250304,NonzeroSquareRowTable.r7.form),(51034067214005069414400,NonzeroSquareRowTable.r8.form),(4541301721552218226688,NonzeroSquareRowTable.r9.form),(-59630646405559980,NonzeroSquareRowTable.r11.form),(-29810140005021780,NonzeroSquareRowTable.r12.form),(18974288567084930,NonzeroSquareRowTable.r13.form),(21654614074479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(2165461407447919,NonzeroSquareRowTable.r20.form),(2165461407447919,NonzeroSquareRowTable.r21.form),(2165461407447919,NonzeroSquareRowTable.r22.form),(-4330922814895838,NonzeroSquareRowTable.r23.form),(-8661845629791676,NonzeroSquareRowTable.r24.form),(8661845629791676,NonzeroSquareRowTable.r25.form),(4330922814895838,NonzeroSquareRowTable.r27.form),(8661845629791676,NonzeroSquareRowTable.r28.form),(8661845629791676,NonzeroSquareRowTable.r29.form),(8661845629791676,NonzeroSquareRowTable.r32.form),(4330922814895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 3045289589939761083070 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,98284075225448645062524141568),(1,28045396054448409481471590400),(2,34994150550620905913152700416),(3,34994150550620905913152700416),(5,45133805659832929389900),(6,242630952535764245877023047680),(10,7199132565930920186428260352),(11,-162560953026396222562574),(12,-46865499127125093966734),(13,73611673037693721783384),(14,-22566924351412618919936),(15,61447088378930278274896),(16,68789821219010273909494),(17,176578926001882560),(20,14223647178771267324146),(21,20477267289590383134100),(22,14223647178771267324146),(23,-3432813914266071408476),(25,13373086955284313908325),(26,-12507240221638231619908),(27,10059662608278233075042),(28,13373086955284313908325),(29,13373086955284313908325),(30,25014480443276463239816),(31,13373086955284313908325),(34,6253620110819115809954),(35,22566902829916464694950),(40,19398642)]
private def b0wq : List (ℤ × Form) := [(98284075225448645062524141568,NonzeroSquareRowTable.r0.form),(28045396054448409481471590400,NonzeroSquareRowTable.r1.form),(34994150550620905913152700416,NonzeroSquareRowTable.r2.form),(34994150550620905913152700416,NonzeroSquareRowTable.r3.form),(45133805659832929389900,NonzeroSquareRowTable.r5.form),(242630952535764245877023047680,NonzeroSquareRowTable.r6.form),(7199132565930920186428260352,NonzeroSquareRowTable.r10.form),(-162560953026396222562574,NonzeroSquareRowTable.r11.form),(-46865499127125093966734,NonzeroSquareRowTable.r12.form),(73611673037693721783384,NonzeroSquareRowTable.r13.form),(-22566924351412618919936,NonzeroSquareRowTable.r14.form),(61447088378930278274896,NonzeroSquareRowTable.r15.form),(68789821219010273909494,NonzeroSquareRowTable.r16.form),(176578926001882560,NonzeroSquareRowTable.r17.form),(14223647178771267324146,NonzeroSquareRowTable.r20.form),(20477267289590383134100,NonzeroSquareRowTable.r21.form),(14223647178771267324146,NonzeroSquareRowTable.r22.form),(-3432813914266071408476,NonzeroSquareRowTable.r23.form),(13373086955284313908325,NonzeroSquareRowTable.r25.form),(-12507240221638231619908,NonzeroSquareRowTable.r26.form),(10059662608278233075042,NonzeroSquareRowTable.r27.form),(13373086955284313908325,NonzeroSquareRowTable.r28.form),(13373086955284313908325,NonzeroSquareRowTable.r29.form),(25014480443276463239816,NonzeroSquareRowTable.r30.form),(13373086955284313908325,NonzeroSquareRowTable.r31.form),(6253620110819115809954,NonzeroSquareRowTable.r34.form),(22566902829916464694950,NonzeroSquareRowTable.r35.form),(19398642,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 239769530800096577041312017 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,54495615154544550346752),(1,18165205051514850115584),(2,27247807577272275173376),(3,27247807577272275173376),(6,70558947662353334796288),(7,8020819339823271641088),(8,51035903007175108198400),(9,4541301262878712528896),(11,-59630662353943770),(12,-29810158965286170),(13,18973408818435260),(15,21654611887353480),(17,45513218400),(20,2165461188735348),(21,2165461188735348),(22,2165461188735348),(23,-4330922377470696),(24,-8661844754941392),(25,8661844754941392),(27,4330922377470696),(28,8661844754941392),(29,8661844754941392),(32,8661844754941392),(36,4330922377470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(54495615154544550346752,NonzeroSquareRowTable.r0.form),(18165205051514850115584,NonzeroSquareRowTable.r1.form),(27247807577272275173376,NonzeroSquareRowTable.r2.form),(27247807577272275173376,NonzeroSquareRowTable.r3.form),(70558947662353334796288,NonzeroSquareRowTable.r6.form),(8020819339823271641088,NonzeroSquareRowTable.r7.form),(51035903007175108198400,NonzeroSquareRowTable.r8.form),(4541301262878712528896,NonzeroSquareRowTable.r9.form),(-59630662353943770,NonzeroSquareRowTable.r11.form),(-29810158965286170,NonzeroSquareRowTable.r12.form),(18973408818435260,NonzeroSquareRowTable.r13.form),(21654611887353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(2165461188735348,NonzeroSquareRowTable.r20.form),(2165461188735348,NonzeroSquareRowTable.r21.form),(2165461188735348,NonzeroSquareRowTable.r22.form),(-4330922377470696,NonzeroSquareRowTable.r23.form),(-8661844754941392,NonzeroSquareRowTable.r24.form),(8661844754941392,NonzeroSquareRowTable.r25.form),(4330922377470696,NonzeroSquareRowTable.r27.form),(8661844754941392,NonzeroSquareRowTable.r28.form),(8661844754941392,NonzeroSquareRowTable.r29.form),(8661844754941392,NonzeroSquareRowTable.r32.form),(4330922377470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 3045439434681859649670 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,74583315305860658955905138688),(1,12430552550976776492650856448),(5,92005388107905955547700),(6,432801133224013929457637130240),(10,49722210203907105970603425792),(11,-241939758553445142943164),(12,-35564096119814233282044),(13,47418794826418977709392),(14,-46002737925582621769728),(15,103860086814510699975048),(16,170739976736741166732510),(17,27963150359769833007620),(18,27962835381163524197540),(20,63076691727627094447101),(21,28928696380278861100599),(22,28928696380278861100599),(23,-23709397413209488854696),(25,5927349353302372213674),(26,-34147995347348233346502),(27,11854698706604744427348),(28,5927349353302372213674),(29,5927349353302372213674),(30,68295990694696466693004),(31,5927349353302372213674),(35,46002694053952977773850),(37,34147995347348233346502),(40,34602981)]
private def b0wq : List (ℤ × Form) := [(74583315305860658955905138688,NonzeroSquareRowTable.r0.form),(12430552550976776492650856448,NonzeroSquareRowTable.r1.form),(92005388107905955547700,NonzeroSquareRowTable.r5.form),(432801133224013929457637130240,NonzeroSquareRowTable.r6.form),(49722210203907105970603425792,NonzeroSquareRowTable.r10.form),(-241939758553445142943164,NonzeroSquareRowTable.r11.form),(-35564096119814233282044,NonzeroSquareRowTable.r12.form),(47418794826418977709392,NonzeroSquareRowTable.r13.form),(-46002737925582621769728,NonzeroSquareRowTable.r14.form),(103860086814510699975048,NonzeroSquareRowTable.r15.form),(170739976736741166732510,NonzeroSquareRowTable.r16.form),(27963150359769833007620,NonzeroSquareRowTable.r17.form),(27962835381163524197540,NonzeroSquareRowTable.r18.form),(63076691727627094447101,NonzeroSquareRowTable.r20.form),(28928696380278861100599,NonzeroSquareRowTable.r21.form),(28928696380278861100599,NonzeroSquareRowTable.r22.form),(-23709397413209488854696,NonzeroSquareRowTable.r23.form),(5927349353302372213674,NonzeroSquareRowTable.r25.form),(-34147995347348233346502,NonzeroSquareRowTable.r26.form),(11854698706604744427348,NonzeroSquareRowTable.r27.form),(5927349353302372213674,NonzeroSquareRowTable.r28.form),(5927349353302372213674,NonzeroSquareRowTable.r29.form),(68295990694696466693004,NonzeroSquareRowTable.r30.form),(5927349353302372213674,NonzeroSquareRowTable.r31.form),(46002694053952977773850,NonzeroSquareRowTable.r35.form),(34147995347348233346502,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 4790065453227781662454126122 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,54495615154544550346752),(1,18165205051514850115584),(2,27247807577272275173376),(3,27247807577272275173376),(6,70558947662353334796288),(7,8020819339823271641088),(8,51035903007175108198400),(9,4541301262878712528896),(11,-59630662353943770),(12,-29810158965286170),(13,18973408818435260),(15,21654611887353480),(17,45513218400),(20,2165461188735348),(21,2165461188735348),(22,2165461188735348),(23,-4330922377470696),(24,-8661844754941392),(25,8661844754941392),(27,4330922377470696),(28,8661844754941392),(29,8661844754941392),(32,8661844754941392),(36,4330922377470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(54495615154544550346752,NonzeroSquareRowTable.r0.form),(18165205051514850115584,NonzeroSquareRowTable.r1.form),(27247807577272275173376,NonzeroSquareRowTable.r2.form),(27247807577272275173376,NonzeroSquareRowTable.r3.form),(70558947662353334796288,NonzeroSquareRowTable.r6.form),(8020819339823271641088,NonzeroSquareRowTable.r7.form),(51035903007175108198400,NonzeroSquareRowTable.r8.form),(4541301262878712528896,NonzeroSquareRowTable.r9.form),(-59630662353943770,NonzeroSquareRowTable.r11.form),(-29810158965286170,NonzeroSquareRowTable.r12.form),(18973408818435260,NonzeroSquareRowTable.r13.form),(21654611887353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(2165461188735348,NonzeroSquareRowTable.r20.form),(2165461188735348,NonzeroSquareRowTable.r21.form),(2165461188735348,NonzeroSquareRowTable.r22.form),(-4330922377470696,NonzeroSquareRowTable.r23.form),(-8661844754941392,NonzeroSquareRowTable.r24.form),(8661844754941392,NonzeroSquareRowTable.r25.form),(4330922377470696,NonzeroSquareRowTable.r27.form),(8661844754941392,NonzeroSquareRowTable.r28.form),(8661844754941392,NonzeroSquareRowTable.r29.form),(8661844754941392,NonzeroSquareRowTable.r32.form),(4330922377470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 3045439434681859649670 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,393153462970401685742559428608),(1,112187318968049510455881760768),(2,139985225418947688496365568000),(3,139985225418947688496365568000),(5,180534854163310846092300),(6,970523907681015901662876794880),(10,28793599615354976334430339072),(11,-650252042127331536963194),(12,-187470180020523875113754),(13,294460344746828416182672),(14,-90267513167464336719872),(15,245788571527693391126584),(16,275150806890001658130526),(17,365348169693790080),(20,56892348542057986022900),(21,81906058259330864034766),(22,56892348542057986022900),(23,-13729858215024459998336),(25,53495082363152270534459),(26,-50027419434545756023732),(27,40240007647109667022418),(28,53495082363152270534459),(29,53495082363152270534459),(30,100054838869091512047464),(31,53495082363152270534459),(34,25013709717272878011866),(35,90267427081655423046150),(41,38797284)]
private def b0wq : List (ℤ × Form) := [(393153462970401685742559428608,NonzeroSquareRowTable.r0.form),(112187318968049510455881760768,NonzeroSquareRowTable.r1.form),(139985225418947688496365568000,NonzeroSquareRowTable.r2.form),(139985225418947688496365568000,NonzeroSquareRowTable.r3.form),(180534854163310846092300,NonzeroSquareRowTable.r5.form),(970523907681015901662876794880,NonzeroSquareRowTable.r6.form),(28793599615354976334430339072,NonzeroSquareRowTable.r10.form),(-650252042127331536963194,NonzeroSquareRowTable.r11.form),(-187470180020523875113754,NonzeroSquareRowTable.r12.form),(294460344746828416182672,NonzeroSquareRowTable.r13.form),(-90267513167464336719872,NonzeroSquareRowTable.r14.form),(245788571527693391126584,NonzeroSquareRowTable.r15.form),(275150806890001658130526,NonzeroSquareRowTable.r16.form),(365348169693790080,NonzeroSquareRowTable.r17.form),(56892348542057986022900,NonzeroSquareRowTable.r20.form),(81906058259330864034766,NonzeroSquareRowTable.r21.form),(56892348542057986022900,NonzeroSquareRowTable.r22.form),(-13729858215024459998336,NonzeroSquareRowTable.r23.form),(53495082363152270534459,NonzeroSquareRowTable.r25.form),(-50027419434545756023732,NonzeroSquareRowTable.r26.form),(40240007647109667022418,NonzeroSquareRowTable.r27.form),(53495082363152270534459,NonzeroSquareRowTable.r28.form),(53495082363152270534459,NonzeroSquareRowTable.r29.form),(100054838869091512047464,NonzeroSquareRowTable.r30.form),(53495082363152270534459,NonzeroSquareRowTable.r31.form),(25013709717272878011866,NonzeroSquareRowTable.r34.form),(90267427081655423046150,NonzeroSquareRowTable.r35.form),(38797284,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 956545334642276554190511999 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,108991241262757375377408),(1,36330413754252458459136),(2,54495620631378687688704),(3,54495620631378687688704),(6,141117817353613598523392),(7,16041548138348955041792),(8,102068134376975735193600),(9,9082603438563114614784),(11,-119261292751489150),(12,-59620279980233350),(13,37948577115195540),(15,43309228127303670),(17,47084245600),(20,4330922812730367),(21,4330922812730367),(22,4330922812730367),(23,-8661845625460734),(24,-17323691250921468),(25,17323691250921468),(27,8661845625460734),(28,17323691250921468),(29,17323691250921468),(32,17323691250921468),(36,8661845625460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(108991241262757375377408,NonzeroSquareRowTable.r0.form),(36330413754252458459136,NonzeroSquareRowTable.r1.form),(54495620631378687688704,NonzeroSquareRowTable.r2.form),(54495620631378687688704,NonzeroSquareRowTable.r3.form),(141117817353613598523392,NonzeroSquareRowTable.r6.form),(16041548138348955041792,NonzeroSquareRowTable.r7.form),(102068134376975735193600,NonzeroSquareRowTable.r8.form),(9082603438563114614784,NonzeroSquareRowTable.r9.form),(-119261292751489150,NonzeroSquareRowTable.r11.form),(-59620279980233350,NonzeroSquareRowTable.r12.form),(37948577115195540,NonzeroSquareRowTable.r13.form),(43309228127303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(4330922812730367,NonzeroSquareRowTable.r20.form),(4330922812730367,NonzeroSquareRowTable.r21.form),(4330922812730367,NonzeroSquareRowTable.r22.form),(-8661845625460734,NonzeroSquareRowTable.r23.form),(-17323691250921468,NonzeroSquareRowTable.r24.form),(17323691250921468,NonzeroSquareRowTable.r25.form),(8661845625460734,NonzeroSquareRowTable.r27.form),(17323691250921468,NonzeroSquareRowTable.r28.form),(17323691250921468,NonzeroSquareRowTable.r29.form),(17323691250921468,NonzeroSquareRowTable.r32.form),(8661845625460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 6090579176833907730340 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,21309595343480901341722705920),(1,3551599223913483556953784320),(5,26287248488133955974300),(6,123657479063048210524730818560),(10,14206396895653934227815137280),(11,-69125687793030315335490),(12,-10161206886043978377210),(13,13548275848058637836280),(14,-13143636778815798116352),(15,29674317450148615433370),(16,48782776410261592640400),(17,7989991675979632819388),(18,7989945125829464358428),(20,18021901885093137251190),(21,8265346603040818723110),(22,8265346603040818723110),(23,-6774137924029318918140),(25,1693534481007329729535),(26,-9756555282052318528080),(27,3387068962014659459070),(28,1693534481007329729535),(29,1693534481007329729535),(30,19513110564104637056160),(31,1693534481007329729535),(35,13143624244066977987150),(37,9756555282052318528080),(41,4943283)]
private def b0wq : List (ℤ × Form) := [(21309595343480901341722705920,NonzeroSquareRowTable.r0.form),(3551599223913483556953784320,NonzeroSquareRowTable.r1.form),(26287248488133955974300,NonzeroSquareRowTable.r5.form),(123657479063048210524730818560,NonzeroSquareRowTable.r6.form),(14206396895653934227815137280,NonzeroSquareRowTable.r10.form),(-69125687793030315335490,NonzeroSquareRowTable.r11.form),(-10161206886043978377210,NonzeroSquareRowTable.r12.form),(13548275848058637836280,NonzeroSquareRowTable.r13.form),(-13143636778815798116352,NonzeroSquareRowTable.r14.form),(29674317450148615433370,NonzeroSquareRowTable.r15.form),(48782776410261592640400,NonzeroSquareRowTable.r16.form),(7989991675979632819388,NonzeroSquareRowTable.r17.form),(7989945125829464358428,NonzeroSquareRowTable.r18.form),(18021901885093137251190,NonzeroSquareRowTable.r20.form),(8265346603040818723110,NonzeroSquareRowTable.r21.form),(8265346603040818723110,NonzeroSquareRowTable.r22.form),(-6774137924029318918140,NonzeroSquareRowTable.r23.form),(1693534481007329729535,NonzeroSquareRowTable.r25.form),(-9756555282052318528080,NonzeroSquareRowTable.r26.form),(3387068962014659459070,NonzeroSquareRowTable.r27.form),(1693534481007329729535,NonzeroSquareRowTable.r28.form),(1693534481007329729535,NonzeroSquareRowTable.r29.form),(19513110564104637056160,NonzeroSquareRowTable.r30.form),(1693534481007329729535,NonzeroSquareRowTable.r31.form),(13143624244066977987150,NonzeroSquareRowTable.r35.form),(9756555282052318528080,NonzeroSquareRowTable.r37.form),(4943283,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 1368255720602387898617421501 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,108991241262757375377408),(1,36330413754252458459136),(2,54495620631378687688704),(3,54495620631378687688704),(6,141117817353613598523392),(7,16041548138348955041792),(8,102068134376975735193600),(9,9082603438563114614784),(11,-119261292751489150),(12,-59620279980233350),(13,37948577115195540),(15,43309228127303670),(17,47084245600),(20,4330922812730367),(21,4330922812730367),(22,4330922812730367),(23,-8661845625460734),(24,-17323691250921468),(25,17323691250921468),(27,8661845625460734),(28,17323691250921468),(29,17323691250921468),(32,17323691250921468),(36,8661845625460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(108991241262757375377408,NonzeroSquareRowTable.r0.form),(36330413754252458459136,NonzeroSquareRowTable.r1.form),(54495620631378687688704,NonzeroSquareRowTable.r2.form),(54495620631378687688704,NonzeroSquareRowTable.r3.form),(141117817353613598523392,NonzeroSquareRowTable.r6.form),(16041548138348955041792,NonzeroSquareRowTable.r7.form),(102068134376975735193600,NonzeroSquareRowTable.r8.form),(9082603438563114614784,NonzeroSquareRowTable.r9.form),(-119261292751489150,NonzeroSquareRowTable.r11.form),(-59620279980233350,NonzeroSquareRowTable.r12.form),(37948577115195540,NonzeroSquareRowTable.r13.form),(43309228127303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(4330922812730367,NonzeroSquareRowTable.r20.form),(4330922812730367,NonzeroSquareRowTable.r21.form),(4330922812730367,NonzeroSquareRowTable.r22.form),(-8661845625460734,NonzeroSquareRowTable.r23.form),(-17323691250921468,NonzeroSquareRowTable.r24.form),(17323691250921468,NonzeroSquareRowTable.r25.form),(8661845625460734,NonzeroSquareRowTable.r27.form),(17323691250921468,NonzeroSquareRowTable.r28.form),(17323691250921468,NonzeroSquareRowTable.r29.form),(17323691250921468,NonzeroSquareRowTable.r32.form),(8661845625460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 6090579176833907730340 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,98284075176304323986754371584),(1,28045396040424999755865653248),(2,34994150533122837274219773952),(3,34994150533122837274219773952),(5,45133805637265976390100),(6,242630952414448376575835504640),(10,7199132562331487200803291136),(11,-162560952945114469796462),(12,-46865499103691255563142),(13,73611673000886117696040),(14,-22566924340129131659264),(15,61447088348206568845186),(16,68789821184616353139604),(17,176578926001882560),(20,14223647171659655486162),(21,20477267279352051226126),(22,14223647171659655486162),(23,-3432813912549728012468),(25,13373086948597431066449),(26,-12507240215384791479928),(27,10059662603248196715122),(28,13373086948597431066449),(29,13373086948597431066449),(30,25014480430769582959856),(31,13373086948597431066449),(34,6253620107692395739964),(35,22566902818632988195050),(42,9699321)]
private def b0wq : List (ℤ × Form) := [(98284075176304323986754371584,NonzeroSquareRowTable.r0.form),(28045396040424999755865653248,NonzeroSquareRowTable.r1.form),(34994150533122837274219773952,NonzeroSquareRowTable.r2.form),(34994150533122837274219773952,NonzeroSquareRowTable.r3.form),(45133805637265976390100,NonzeroSquareRowTable.r5.form),(242630952414448376575835504640,NonzeroSquareRowTable.r6.form),(7199132562331487200803291136,NonzeroSquareRowTable.r10.form),(-162560952945114469796462,NonzeroSquareRowTable.r11.form),(-46865499103691255563142,NonzeroSquareRowTable.r12.form),(73611673000886117696040,NonzeroSquareRowTable.r13.form),(-22566924340129131659264,NonzeroSquareRowTable.r14.form),(61447088348206568845186,NonzeroSquareRowTable.r15.form),(68789821184616353139604,NonzeroSquareRowTable.r16.form),(176578926001882560,NonzeroSquareRowTable.r17.form),(14223647171659655486162,NonzeroSquareRowTable.r20.form),(20477267279352051226126,NonzeroSquareRowTable.r21.form),(14223647171659655486162,NonzeroSquareRowTable.r22.form),(-3432813912549728012468,NonzeroSquareRowTable.r23.form),(13373086948597431066449,NonzeroSquareRowTable.r25.form),(-12507240215384791479928,NonzeroSquareRowTable.r26.form),(10059662603248196715122,NonzeroSquareRowTable.r27.form),(13373086948597431066449,NonzeroSquareRowTable.r28.form),(13373086948597431066449,NonzeroSquareRowTable.r29.form),(25014480430769582959856,NonzeroSquareRowTable.r30.form),(13373086948597431066449,NonzeroSquareRowTable.r31.form),(6253620107692395739964,NonzeroSquareRowTable.r34.form),(22566902818632988195050,NonzeroSquareRowTable.r35.form),(9699321,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 239769530679925857717535623 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,21798246050918647726080),(1,7266082016972882575360),(2,10899123025459323863040),(3,10899123025459323863040),(6,28223579050829531840512),(7,3208327734325172764672),(8,20414361192663162552320),(9,1816520504243220643840),(11,-23852264929651346),(12,-11924063580152426),(13,7589363523579240),(15,8661844750610450),(17,18205287360),(20,866184475061045),(21,866184475061045),(22,866184475061045),(23,-1732368950122090),(24,-3464737900244180),(25,3464737900244180),(27,1732368950122090),(28,3464737900244180),(29,3464737900244180),(32,3464737900244180),(36,1732368950122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(21798246050918647726080,NonzeroSquareRowTable.r0.form),(7266082016972882575360,NonzeroSquareRowTable.r1.form),(10899123025459323863040,NonzeroSquareRowTable.r2.form),(10899123025459323863040,NonzeroSquareRowTable.r3.form),(28223579050829531840512,NonzeroSquareRowTable.r6.form),(3208327734325172764672,NonzeroSquareRowTable.r7.form),(20414361192663162552320,NonzeroSquareRowTable.r8.form),(1816520504243220643840,NonzeroSquareRowTable.r9.form),(-23852264929651346,NonzeroSquareRowTable.r11.form),(-11924063580152426,NonzeroSquareRowTable.r12.form),(7589363523579240,NonzeroSquareRowTable.r13.form),(8661844750610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(866184475061045,NonzeroSquareRowTable.r20.form),(866184475061045,NonzeroSquareRowTable.r21.form),(866184475061045,NonzeroSquareRowTable.r22.form),(-1732368950122090,NonzeroSquareRowTable.r23.form),(-3464737900244180,NonzeroSquareRowTable.r24.form),(3464737900244180,NonzeroSquareRowTable.r25.form),(1732368950122090,NonzeroSquareRowTable.r27.form),(3464737900244180,NonzeroSquareRowTable.r28.form),(3464737900244180,NonzeroSquareRowTable.r29.form),(3464737900244180,NonzeroSquareRowTable.r32.form),(1732368950122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 1218175773263620972708 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,149166630537136666862715666432),(1,24861105089522777810452611072),(5,184010776123806211862700),(6,865602266015225323518469079040),(10,99444420358091111241810444288),(11,-483879516864949221792786),(12,-71128192204063733512266),(13,94837589605418311349688),(14,-92005475805162350051328),(15,207720173525160789700122),(16,341479953302742640469640),(17,55926300691575011741744),(18,55925670734362394121584),(20,126153383392177369978314),(21,57857392731628841884386),(22,57857392731628841884386),(23,-47418794802709155674844),(25,11854698700677288918711),(26,-68295990660548528093928),(27,23709397401354577837422),(28,11854698700677288918711),(29,11854698700677288918711),(30,136591981321097056187856),(31,11854698700677288918711),(35,92005388061903105931350),(37,68295990660548528093928),(42,34602981)]
private def b0wq : List (ℤ × Form) := [(149166630537136666862715666432,NonzeroSquareRowTable.r0.form),(24861105089522777810452611072,NonzeroSquareRowTable.r1.form),(184010776123806211862700,NonzeroSquareRowTable.r5.form),(865602266015225323518469079040,NonzeroSquareRowTable.r6.form),(99444420358091111241810444288,NonzeroSquareRowTable.r10.form),(-483879516864949221792786,NonzeroSquareRowTable.r11.form),(-71128192204063733512266,NonzeroSquareRowTable.r12.form),(94837589605418311349688,NonzeroSquareRowTable.r13.form),(-92005475805162350051328,NonzeroSquareRowTable.r14.form),(207720173525160789700122,NonzeroSquareRowTable.r15.form),(341479953302742640469640,NonzeroSquareRowTable.r16.form),(55926300691575011741744,NonzeroSquareRowTable.r17.form),(55925670734362394121584,NonzeroSquareRowTable.r18.form),(126153383392177369978314,NonzeroSquareRowTable.r20.form),(57857392731628841884386,NonzeroSquareRowTable.r21.form),(57857392731628841884386,NonzeroSquareRowTable.r22.form),(-47418794802709155674844,NonzeroSquareRowTable.r23.form),(11854698700677288918711,NonzeroSquareRowTable.r25.form),(-68295990660548528093928,NonzeroSquareRowTable.r26.form),(23709397401354577837422,NonzeroSquareRowTable.r27.form),(11854698700677288918711,NonzeroSquareRowTable.r28.form),(11854698700677288918711,NonzeroSquareRowTable.r29.form),(136591981321097056187856,NonzeroSquareRowTable.r30.form),(11854698700677288918711,NonzeroSquareRowTable.r31.form),(92005388061903105931350,NonzeroSquareRowTable.r35.form),(68295990660548528093928,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 9580130901664516731607377261 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,21798246050918647726080),(1,7266082016972882575360),(2,10899123025459323863040),(3,10899123025459323863040),(6,28223579050829531840512),(7,3208327734325172764672),(8,20414361192663162552320),(9,1816520504243220643840),(11,-23852264929651346),(12,-11924063580152426),(13,7589363523579240),(15,8661844750610450),(17,18205287360),(20,866184475061045),(21,866184475061045),(22,866184475061045),(23,-1732368950122090),(24,-3464737900244180),(25,3464737900244180),(27,1732368950122090),(28,3464737900244180),(29,3464737900244180),(32,3464737900244180),(36,1732368950122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(21798246050918647726080,NonzeroSquareRowTable.r0.form),(7266082016972882575360,NonzeroSquareRowTable.r1.form),(10899123025459323863040,NonzeroSquareRowTable.r2.form),(10899123025459323863040,NonzeroSquareRowTable.r3.form),(28223579050829531840512,NonzeroSquareRowTable.r6.form),(3208327734325172764672,NonzeroSquareRowTable.r7.form),(20414361192663162552320,NonzeroSquareRowTable.r8.form),(1816520504243220643840,NonzeroSquareRowTable.r9.form),(-23852264929651346,NonzeroSquareRowTable.r11.form),(-11924063580152426,NonzeroSquareRowTable.r12.form),(7589363523579240,NonzeroSquareRowTable.r13.form),(8661844750610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(866184475061045,NonzeroSquareRowTable.r20.form),(866184475061045,NonzeroSquareRowTable.r21.form),(866184475061045,NonzeroSquareRowTable.r22.form),(-1732368950122090,NonzeroSquareRowTable.r23.form),(-3464737900244180,NonzeroSquareRowTable.r24.form),(3464737900244180,NonzeroSquareRowTable.r25.form),(1732368950122090,NonzeroSquareRowTable.r27.form),(3464737900244180,NonzeroSquareRowTable.r28.form),(3464737900244180,NonzeroSquareRowTable.r29.form),(3464737900244180,NonzeroSquareRowTable.r32.form),(1732368950122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 1218175773263620972708 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
