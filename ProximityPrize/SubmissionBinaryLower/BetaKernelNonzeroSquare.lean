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
def r18 : Row := ⟨(n (-71152) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r19 : Row := ⟨(n (-421270) (n 0 (n 2 z z) z) (n 1 z z)), .lt⟩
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
def r33 : Row := ⟨(n 206595319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r34 : Row := ⟨(n (-4) (n 0 (n (-7) (n 0 (n 4 z z) z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 1 (n (-2) z z) z))), .le⟩
def r35 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n (-4194304) z z))) z) (n 0 (n 0 (n 0 (n 1 (n (-2097152) z z) z) z) z) z)), .le⟩
def r36 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-4194304) z z))) (n 0 z (n 0 z (n (-2097152) z z))))), .le⟩
def r37 : Row := ⟨(n 0 (n 0 (n (-3) (n 0 (n 2 z z) z) z) z) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r38 : Row := ⟨(n 211838194 (n (-1) (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r39 : Row := ⟨(n (-21536454218002697059652) (n 3897828614895838 (n 0 (n 4708424560 z z) z) (n 5365823801004356 z z)) (n 0 (n 10733513081111996 z z) (n (-3415371313416986) z z))), .le⟩
def r40 : Row := ⟨(n (-21536422404735589155738) (n 3897828177470696 (n 0 (n 9102643680 z z) z) (n 5365827593057234 z z)) (n 0 (n 10733516270788754 z z) (n (-3415195363687052) z z))), .le⟩
def r41 : Row := ⟨(n (-43072908412075951969270) (n 7795657225460734 (n 0 (n 9416849120 z z) z) (n 10731647596046670 z z)) (n 0 (n 21467026150297830 z z) (n (-6830742623039108) z z))), .le⟩
def r42 : Row := ⟨(n (-43072844785541736161442) (n 7795656350610450 (n 0 (n 18205287360 z z) z) (n 10731655180152426 z z)) (n 0 (n 21467032529651346 z z) (n (-6830390723579240) z z))), .le⟩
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
  checked_lin2 rows active0 b0w b0wq 161509399 x hx h (by decide)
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
  checked_lin2 rows active1 b0w b0wq 161509399 x hx h (by decide)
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
  checked_lin2 rows active2 b0w b0wq 161509399 x hx h (by decide)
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
  checked_lin2 rows active3 b0w b0wq 161509399 x hx h (by decide)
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
  checked_lin2 rows active4 b0w b0wq 161509400 x hx h (by decide)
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
  checked_lin2 rows active5 b0w b0wq 161509400 x hx h (by decide)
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
  checked_lin2 rows active6 b0w b0wq 161509400 x hx h (by decide)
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
  checked_lin2 rows active7 b0w b0wq 161509400 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,306639754770795478076287352832),(1,85940873071847474819728670720),(2,104502741830144685421042335744),(3,104502741830144685421042335744),(5,154306960574009851429800),(6,826256552273774776921368821760),(10,30255266796955843015787675648),(11,-540207055589947822092846),(12,-146217229257009257352966),(13,228176832635159696443436),(14,-77153553866367667535872),(15,208948107187227018852874),(16,247635670411665341210086),(17,345599619853357520),(20,52238085067644410735289),(21,74750418741432169027115),(22,52238085067644410735289),(23,-14426835440137788303274),(25,40979801689075219545235),(26,-45024667347575516583652),(27,32128812939429409131248),(28,40979801689075219545235),(29,40979801689075219545235),(30,90049334695151033167304),(31,40979801689075219545235),(34,22512333673787758291826),(35,77153480287004925714900),(39,73400267)]
private def b0wq : List (ℤ × Form) := [(306639754770795478076287352832,NonzeroSquareRowTable.r0.form),(85940873071847474819728670720,NonzeroSquareRowTable.r1.form),(104502741830144685421042335744,NonzeroSquareRowTable.r2.form),(104502741830144685421042335744,NonzeroSquareRowTable.r3.form),(154306960574009851429800,NonzeroSquareRowTable.r5.form),(826256552273774776921368821760,NonzeroSquareRowTable.r6.form),(30255266796955843015787675648,NonzeroSquareRowTable.r10.form),(-540207055589947822092846,NonzeroSquareRowTable.r11.form),(-146217229257009257352966,NonzeroSquareRowTable.r12.form),(228176832635159696443436,NonzeroSquareRowTable.r13.form),(-77153553866367667535872,NonzeroSquareRowTable.r14.form),(208948107187227018852874,NonzeroSquareRowTable.r15.form),(247635670411665341210086,NonzeroSquareRowTable.r16.form),(345599619853357520,NonzeroSquareRowTable.r17.form),(52238085067644410735289,NonzeroSquareRowTable.r20.form),(74750418741432169027115,NonzeroSquareRowTable.r21.form),(52238085067644410735289,NonzeroSquareRowTable.r22.form),(-14426835440137788303274,NonzeroSquareRowTable.r23.form),(40979801689075219545235,NonzeroSquareRowTable.r25.form),(-45024667347575516583652,NonzeroSquareRowTable.r26.form),(32128812939429409131248,NonzeroSquareRowTable.r27.form),(40979801689075219545235,NonzeroSquareRowTable.r28.form),(40979801689075219545235,NonzeroSquareRowTable.r29.form),(90049334695151033167304,NonzeroSquareRowTable.r30.form),(40979801689075219545235,NonzeroSquareRowTable.r31.form),(22512333673787758291826,NonzeroSquareRowTable.r34.form),(77153480287004925714900,NonzeroSquareRowTable.r35.form),(73400267,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 112784905112983202864253293 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,49046034452316218720256),(1,16348678150772072906752),(2,24523017226158109360128),(3,24523017226158109360128),(6,63503007673084704456704),(7,7218706127303217250304),(8,45930626850485069414400),(9,4087169537693018226688),(11,-53667565405559980),(12,-26829119005021780),(13,17076856567084930),(15,19489143074479190),(17,23542122800),(20,1948914307447919),(21,1948914307447919),(22,1948914307447919),(23,-3897828614895838),(24,-7795657229791676),(25,7795657229791676),(27,3897828614895838),(28,7795657229791676),(29,7795657229791676),(32,7795657229791676),(36,3897828614895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(49046034452316218720256,NonzeroSquareRowTable.r0.form),(16348678150772072906752,NonzeroSquareRowTable.r1.form),(24523017226158109360128,NonzeroSquareRowTable.r2.form),(24523017226158109360128,NonzeroSquareRowTable.r3.form),(63503007673084704456704,NonzeroSquareRowTable.r6.form),(7218706127303217250304,NonzeroSquareRowTable.r7.form),(45930626850485069414400,NonzeroSquareRowTable.r8.form),(4087169537693018226688,NonzeroSquareRowTable.r9.form),(-53667565405559980,NonzeroSquareRowTable.r11.form),(-26829119005021780,NonzeroSquareRowTable.r12.form),(17076856567084930,NonzeroSquareRowTable.r13.form),(19489143074479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(1948914307447919,NonzeroSquareRowTable.r20.form),(1948914307447919,NonzeroSquareRowTable.r21.form),(1948914307447919,NonzeroSquareRowTable.r22.form),(-3897828614895838,NonzeroSquareRowTable.r23.form),(-7795657229791676,NonzeroSquareRowTable.r24.form),(7795657229791676,NonzeroSquareRowTable.r25.form),(3897828614895838,NonzeroSquareRowTable.r27.form),(7795657229791676,NonzeroSquareRowTable.r28.form),(7795657229791676,NonzeroSquareRowTable.r29.form),(7795657229791676,NonzeroSquareRowTable.r32.form),(3897828614895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 2671240164611553593070 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,22375039544855339708725592064),(1,3729173257475889951454265344),(5,27601599943733898508800),(6,129840307799129828796986818560),(10,14916693029903559805817061376),(11,-72581933662407478573662),(12,-10669250271251363615382),(13,14225667028335151487176),(14,-13800813133347980050432),(15,31158016700817686380594),(16,51221916073915806913030),(17,8389501817520480668202),(18,8389447509011950797082),(20,18922991579258529945703),(21,8678608364475368563097),(22,8678608364475368563097),(23,-7112833514167575743588),(25,1778208378541893935897),(26,-10244383214783161382606),(27,3556416757083787871794),(28,1778208378541893935897),(29,1778208378541893935897),(30,20488766429566322765212),(31,1778208378541893935897),(35,13800799971866949254400),(37,10244383214783161382606),(39,11534327)]
private def b0wq : List (ℤ × Form) := [(22375039544855339708725592064,NonzeroSquareRowTable.r0.form),(3729173257475889951454265344,NonzeroSquareRowTable.r1.form),(27601599943733898508800,NonzeroSquareRowTable.r5.form),(129840307799129828796986818560,NonzeroSquareRowTable.r6.form),(14916693029903559805817061376,NonzeroSquareRowTable.r10.form),(-72581933662407478573662,NonzeroSquareRowTable.r11.form),(-10669250271251363615382,NonzeroSquareRowTable.r12.form),(14225667028335151487176,NonzeroSquareRowTable.r13.form),(-13800813133347980050432,NonzeroSquareRowTable.r14.form),(31158016700817686380594,NonzeroSquareRowTable.r15.form),(51221916073915806913030,NonzeroSquareRowTable.r16.form),(8389501817520480668202,NonzeroSquareRowTable.r17.form),(8389447509011950797082,NonzeroSquareRowTable.r18.form),(18922991579258529945703,NonzeroSquareRowTable.r20.form),(8678608364475368563097,NonzeroSquareRowTable.r21.form),(8678608364475368563097,NonzeroSquareRowTable.r22.form),(-7112833514167575743588,NonzeroSquareRowTable.r23.form),(1778208378541893935897,NonzeroSquareRowTable.r25.form),(-10244383214783161382606,NonzeroSquareRowTable.r26.form),(3556416757083787871794,NonzeroSquareRowTable.r27.form),(1778208378541893935897,NonzeroSquareRowTable.r28.form),(1778208378541893935897,NonzeroSquareRowTable.r29.form),(20488766429566322765212,NonzeroSquareRowTable.r30.form),(1778208378541893935897,NonzeroSquareRowTable.r31.form),(13800799971866949254400,NonzeroSquareRowTable.r35.form),(10244383214783161382606,NonzeroSquareRowTable.r37.form),(11534327,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 1178862324210828313911314567 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,49046034452316218720256),(1,16348678150772072906752),(2,24523017226158109360128),(3,24523017226158109360128),(6,63503007673084704456704),(7,7218706127303217250304),(8,45930626850485069414400),(9,4087169537693018226688),(11,-53667565405559980),(12,-26829119005021780),(13,17076856567084930),(15,19489143074479190),(17,23542122800),(20,1948914307447919),(21,1948914307447919),(22,1948914307447919),(23,-3897828614895838),(24,-7795657229791676),(25,7795657229791676),(27,3897828614895838),(28,7795657229791676),(29,7795657229791676),(32,7795657229791676),(36,3897828614895838),(39,5)]
private def b0wq : List (ℤ × Form) := [(49046034452316218720256,NonzeroSquareRowTable.r0.form),(16348678150772072906752,NonzeroSquareRowTable.r1.form),(24523017226158109360128,NonzeroSquareRowTable.r2.form),(24523017226158109360128,NonzeroSquareRowTable.r3.form),(63503007673084704456704,NonzeroSquareRowTable.r6.form),(7218706127303217250304,NonzeroSquareRowTable.r7.form),(45930626850485069414400,NonzeroSquareRowTable.r8.form),(4087169537693018226688,NonzeroSquareRowTable.r9.form),(-53667565405559980,NonzeroSquareRowTable.r11.form),(-26829119005021780,NonzeroSquareRowTable.r12.form),(17076856567084930,NonzeroSquareRowTable.r13.form),(19489143074479190,NonzeroSquareRowTable.r15.form),(23542122800,NonzeroSquareRowTable.r17.form),(1948914307447919,NonzeroSquareRowTable.r20.form),(1948914307447919,NonzeroSquareRowTable.r21.form),(1948914307447919,NonzeroSquareRowTable.r22.form),(-3897828614895838,NonzeroSquareRowTable.r23.form),(-7795657229791676,NonzeroSquareRowTable.r24.form),(7795657229791676,NonzeroSquareRowTable.r25.form),(3897828614895838,NonzeroSquareRowTable.r27.form),(7795657229791676,NonzeroSquareRowTable.r28.form),(7795657229791676,NonzeroSquareRowTable.r29.form),(7795657229791676,NonzeroSquareRowTable.r32.form),(3897828614895838,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r39.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 2671240164611553593070 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,306622559150385085795012706304),(1,85935120625977819670318678016),(2,104494082302740916113449680896),(3,104494082302740916113449680896),(5,154307329877109047443200),(6,826256459549104977615708487680),(10,30258235595688530340925669376),(11,-540198811864609748559342),(12,-146209029746239226243502),(13,228163147164507258003068),(14,-77153738518093363150848),(15,208947890428379107924984),(16,247644148260129095637976),(17,668136476517862560),(20,52240334311413306462801),(21,74753438698697769702617),(22,52240334311413306462801),(23,-14428251073688759966338),(25,40977058709134015879783),(26,-45026208774568926479632),(27,32127456163985597241968),(28,40977058709134015879783),(29,40977058709134015879783),(30,90052417549137852959264),(31,40977058709134015879783),(34,22513104387284463239816),(35,77153664938554523721600),(40,73400267)]
private def b0wq : List (ℤ × Form) := [(306622559150385085795012706304,NonzeroSquareRowTable.r0.form),(85935120625977819670318678016,NonzeroSquareRowTable.r1.form),(104494082302740916113449680896,NonzeroSquareRowTable.r2.form),(104494082302740916113449680896,NonzeroSquareRowTable.r3.form),(154307329877109047443200,NonzeroSquareRowTable.r5.form),(826256459549104977615708487680,NonzeroSquareRowTable.r6.form),(30258235595688530340925669376,NonzeroSquareRowTable.r10.form),(-540198811864609748559342,NonzeroSquareRowTable.r11.form),(-146209029746239226243502,NonzeroSquareRowTable.r12.form),(228163147164507258003068,NonzeroSquareRowTable.r13.form),(-77153738518093363150848,NonzeroSquareRowTable.r14.form),(208947890428379107924984,NonzeroSquareRowTable.r15.form),(247644148260129095637976,NonzeroSquareRowTable.r16.form),(668136476517862560,NonzeroSquareRowTable.r17.form),(52240334311413306462801,NonzeroSquareRowTable.r20.form),(74753438698697769702617,NonzeroSquareRowTable.r21.form),(52240334311413306462801,NonzeroSquareRowTable.r22.form),(-14428251073688759966338,NonzeroSquareRowTable.r23.form),(40977058709134015879783,NonzeroSquareRowTable.r25.form),(-45026208774568926479632,NonzeroSquareRowTable.r26.form),(32127456163985597241968,NonzeroSquareRowTable.r27.form),(40977058709134015879783,NonzeroSquareRowTable.r28.form),(40977058709134015879783,NonzeroSquareRowTable.r29.form),(90052417549137852959264,NonzeroSquareRowTable.r30.form),(40977058709134015879783,NonzeroSquareRowTable.r31.form),(22513104387284463239816,NonzeroSquareRowTable.r34.form),(77153664938554523721600,NonzeroSquareRowTable.r35.form),(73400267,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 115145278887105537075628455 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,49046028948234150346752),(1,16348676316078050115584),(2,24523014474117075173376),(3,24523014474117075173376),(6,63503046623351734796288),(7,7218751393941671641088),(8,45932462643655108198400),(9,4087169079019512528896),(11,-53667581353943770),(12,-26829137965286170),(13,17075976818435260),(15,19489140887353480),(17,45513218400),(20,1948914088735348),(21,1948914088735348),(22,1948914088735348),(23,-3897828177470696),(24,-7795656354941392),(25,7795656354941392),(27,3897828177470696),(28,7795656354941392),(29,7795656354941392),(32,7795656354941392),(36,3897828177470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(49046028948234150346752,NonzeroSquareRowTable.r0.form),(16348676316078050115584,NonzeroSquareRowTable.r1.form),(24523014474117075173376,NonzeroSquareRowTable.r2.form),(24523014474117075173376,NonzeroSquareRowTable.r3.form),(63503046623351734796288,NonzeroSquareRowTable.r6.form),(7218751393941671641088,NonzeroSquareRowTable.r7.form),(45932462643655108198400,NonzeroSquareRowTable.r8.form),(4087169079019512528896,NonzeroSquareRowTable.r9.form),(-53667581353943770,NonzeroSquareRowTable.r11.form),(-26829137965286170,NonzeroSquareRowTable.r12.form),(17075976818435260,NonzeroSquareRowTable.r13.form),(19489140887353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(1948914088735348,NonzeroSquareRowTable.r20.form),(1948914088735348,NonzeroSquareRowTable.r21.form),(1948914088735348,NonzeroSquareRowTable.r22.form),(-3897828177470696,NonzeroSquareRowTable.r23.form),(-7795656354941392,NonzeroSquareRowTable.r24.form),(7795656354941392,NonzeroSquareRowTable.r25.form),(3897828177470696,NonzeroSquareRowTable.r27.form),(7795656354941392,NonzeroSquareRowTable.r28.form),(7795656354941392,NonzeroSquareRowTable.r29.form),(7795656354941392,NonzeroSquareRowTable.r32.form),(3897828177470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 2671386846769875499670 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,22374950066983732620501712896),(1,3729158344497288770083618816),(5,27601606061545318515900),(6,129840293228111137104545710080),(10,14916633377989155080334475264),(11,-72581884048030314314388),(12,-10669207604877344427348),(13,14225610139836459236464),(14,-13800816192256607256576),(15,31158008596504433325016),(16,51222002479067722244170),(17,8388894977473411002540),(18,8388789984604641399180),(20,18923003278679431482367),(21,8678602782865887033533),(22,8678602782865887033533),(23,-7112805069918229618232),(25,1778201267479557404558),(26,-10244400495813544448834),(27,3556402534959114809116),(28,1778201267479557404558),(29,1778201267479557404558),(30,20488800991627088897668),(31,1778201267479557404558),(35,13800803030772659257950),(37,10244400495813544448834),(40,11534327)]
private def b0wq : List (ℤ × Form) := [(22374950066983732620501712896,NonzeroSquareRowTable.r0.form),(3729158344497288770083618816,NonzeroSquareRowTable.r1.form),(27601606061545318515900,NonzeroSquareRowTable.r5.form),(129840293228111137104545710080,NonzeroSquareRowTable.r6.form),(14916633377989155080334475264,NonzeroSquareRowTable.r10.form),(-72581884048030314314388,NonzeroSquareRowTable.r11.form),(-10669207604877344427348,NonzeroSquareRowTable.r12.form),(14225610139836459236464,NonzeroSquareRowTable.r13.form),(-13800816192256607256576,NonzeroSquareRowTable.r14.form),(31158008596504433325016,NonzeroSquareRowTable.r15.form),(51222002479067722244170,NonzeroSquareRowTable.r16.form),(8388894977473411002540,NonzeroSquareRowTable.r17.form),(8388789984604641399180,NonzeroSquareRowTable.r18.form),(18923003278679431482367,NonzeroSquareRowTable.r20.form),(8678602782865887033533,NonzeroSquareRowTable.r21.form),(8678602782865887033533,NonzeroSquareRowTable.r22.form),(-7112805069918229618232,NonzeroSquareRowTable.r23.form),(1778201267479557404558,NonzeroSquareRowTable.r25.form),(-10244400495813544448834,NonzeroSquareRowTable.r26.form),(3556402534959114809116,NonzeroSquareRowTable.r27.form),(1778201267479557404558,NonzeroSquareRowTable.r28.form),(1778201267479557404558,NonzeroSquareRowTable.r29.form),(20488800991627088897668,NonzeroSquareRowTable.r30.form),(1778201267479557404558,NonzeroSquareRowTable.r31.form),(13800803030772659257950,NonzeroSquareRowTable.r35.form),(10244400495813544448834,NonzeroSquareRowTable.r37.form),(11534327,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 1179252807952172733857888854 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,49046028948234150346752),(1,16348676316078050115584),(2,24523014474117075173376),(3,24523014474117075173376),(6,63503046623351734796288),(7,7218751393941671641088),(8,45932462643655108198400),(9,4087169079019512528896),(11,-53667581353943770),(12,-26829137965286170),(13,17075976818435260),(15,19489140887353480),(17,45513218400),(20,1948914088735348),(21,1948914088735348),(22,1948914088735348),(23,-3897828177470696),(24,-7795656354941392),(25,7795656354941392),(27,3897828177470696),(28,7795656354941392),(29,7795656354941392),(32,7795656354941392),(36,3897828177470696),(40,5)]
private def b0wq : List (ℤ × Form) := [(49046028948234150346752,NonzeroSquareRowTable.r0.form),(16348676316078050115584,NonzeroSquareRowTable.r1.form),(24523014474117075173376,NonzeroSquareRowTable.r2.form),(24523014474117075173376,NonzeroSquareRowTable.r3.form),(63503046623351734796288,NonzeroSquareRowTable.r6.form),(7218751393941671641088,NonzeroSquareRowTable.r7.form),(45932462643655108198400,NonzeroSquareRowTable.r8.form),(4087169079019512528896,NonzeroSquareRowTable.r9.form),(-53667581353943770,NonzeroSquareRowTable.r11.form),(-26829137965286170,NonzeroSquareRowTable.r12.form),(17075976818435260,NonzeroSquareRowTable.r13.form),(19489140887353480,NonzeroSquareRowTable.r15.form),(45513218400,NonzeroSquareRowTable.r17.form),(1948914088735348,NonzeroSquareRowTable.r20.form),(1948914088735348,NonzeroSquareRowTable.r21.form),(1948914088735348,NonzeroSquareRowTable.r22.form),(-3897828177470696,NonzeroSquareRowTable.r23.form),(-7795656354941392,NonzeroSquareRowTable.r24.form),(7795656354941392,NonzeroSquareRowTable.r25.form),(3897828177470696,NonzeroSquareRowTable.r27.form),(7795656354941392,NonzeroSquareRowTable.r28.form),(7795656354941392,NonzeroSquareRowTable.r29.form),(7795656354941392,NonzeroSquareRowTable.r32.form),(3897828177470696,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r40.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 2671386846769875499670 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(0,613279509200879026070802661376),(1,171881746048205158002999689216),(2,209005483544175960973597736960),(3,209005483544175960973597736960),(5,308613920976566713876500),(6,1652513103629483516225849917440),(10,60510533560292749091205545984),(11,-1080414110579663535259558),(12,-292434458351554406199838),(13,456353665016789122618104),(14,-154307107647008758824960),(15,417896214142288314791018),(16,495271340548179316261052),(17,691199239706715040),(20,104476170077245921174510),(21,149500837399807677198242),(22,104476170077245921174510),(23,-28853670864244818254092),(25,81959603332617358209133),(26,-90049334645123512047464),(27,64257625843159844890786),(28,81959603332617358209133),(29,81959603332617358209133),(30,180098669290247024094928),(31,81959603332617358209133),(34,45024667322561756023732),(35,154306960488283356938250),(41,73400267)]
private def b0wq : List (ℤ × Form) := [(613279509200879026070802661376,NonzeroSquareRowTable.r0.form),(171881746048205158002999689216,NonzeroSquareRowTable.r1.form),(209005483544175960973597736960,NonzeroSquareRowTable.r2.form),(209005483544175960973597736960,NonzeroSquareRowTable.r3.form),(308613920976566713876500,NonzeroSquareRowTable.r5.form),(1652513103629483516225849917440,NonzeroSquareRowTable.r6.form),(60510533560292749091205545984,NonzeroSquareRowTable.r10.form),(-1080414110579663535259558,NonzeroSquareRowTable.r11.form),(-292434458351554406199838,NonzeroSquareRowTable.r12.form),(456353665016789122618104,NonzeroSquareRowTable.r13.form),(-154307107647008758824960,NonzeroSquareRowTable.r14.form),(417896214142288314791018,NonzeroSquareRowTable.r15.form),(495271340548179316261052,NonzeroSquareRowTable.r16.form),(691199239706715040,NonzeroSquareRowTable.r17.form),(104476170077245921174510,NonzeroSquareRowTable.r20.form),(149500837399807677198242,NonzeroSquareRowTable.r21.form),(104476170077245921174510,NonzeroSquareRowTable.r22.form),(-28853670864244818254092,NonzeroSquareRowTable.r23.form),(81959603332617358209133,NonzeroSquareRowTable.r25.form),(-90049334645123512047464,NonzeroSquareRowTable.r26.form),(64257625843159844890786,NonzeroSquareRowTable.r27.form),(81959603332617358209133,NonzeroSquareRowTable.r28.form),(81959603332617358209133,NonzeroSquareRowTable.r29.form),(180098669290247024094928,NonzeroSquareRowTable.r30.form),(81959603332617358209133,NonzeroSquareRowTable.r31.form),(45024667322561756023732,NonzeroSquareRowTable.r34.form),(154306960488283356938250,NonzeroSquareRowTable.r35.form),(73400267,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 225569810095586961757702363 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(0,98092068850136575377408),(1,32697356283378858459136),(2,49046034425068287688704),(3,49046034425068287688704),(6,127006015275610398523392),(7,14437412246585755041792),(8,91861253649935735193600),(9,8174339070844714614784),(11,-107335130751489150),(12,-53658237980233350),(13,34153713115195540),(15,38978286127303670),(17,47084245600),(20,3897828612730367),(21,3897828612730367),(22,3897828612730367),(23,-7795657225460734),(24,-15591314450921468),(25,15591314450921468),(27,7795657225460734),(28,15591314450921468),(29,15591314450921468),(32,15591314450921468),(36,7795657225460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(98092068850136575377408,NonzeroSquareRowTable.r0.form),(32697356283378858459136,NonzeroSquareRowTable.r1.form),(49046034425068287688704,NonzeroSquareRowTable.r2.form),(49046034425068287688704,NonzeroSquareRowTable.r3.form),(127006015275610398523392,NonzeroSquareRowTable.r6.form),(14437412246585755041792,NonzeroSquareRowTable.r7.form),(91861253649935735193600,NonzeroSquareRowTable.r8.form),(8174339070844714614784,NonzeroSquareRowTable.r9.form),(-107335130751489150,NonzeroSquareRowTable.r11.form),(-53658237980233350,NonzeroSquareRowTable.r12.form),(34153713115195540,NonzeroSquareRowTable.r13.form),(38978286127303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(3897828612730367,NonzeroSquareRowTable.r20.form),(3897828612730367,NonzeroSquareRowTable.r21.form),(3897828612730367,NonzeroSquareRowTable.r22.form),(-7795657225460734,NonzeroSquareRowTable.r23.form),(-15591314450921468,NonzeroSquareRowTable.r24.form),(15591314450921468,NonzeroSquareRowTable.r25.form),(7795657225460734,NonzeroSquareRowTable.r27.form),(15591314450921468,NonzeroSquareRowTable.r28.form),(15591314450921468,NonzeroSquareRowTable.r29.form),(15591314450921468,NonzeroSquareRowTable.r32.form),(7795657225460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 5342480326254701920340 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(0,134250237194547387203258941440),(1,22375039532424564533876490240),(5,165609599570397691820100),(6,779041846361976437385115729920),(10,89500158129698258135505960960),(11,-435491601732503807348430),(12,-64015501591943448640470),(13,85354002122591264853960),(14,-82804878754084986814464),(15,186948100101045508033590),(16,307331496272755148482800),(17,50337010877158229735716),(18,50336685026107050508996),(20,113537949412474360758330),(21,52071650157923331061770),(22,52071650157923331061770),(23,-42677001061295632426980),(25,10669250265323908106745),(26,-61466299254551029696560),(27,21338500530647816213490),(28,10669250265323908106745),(29,10669250265323908106745),(30,122932598509102059393120),(31,10669250265323908106745),(35,82804799785198845910050),(37,61466299254551029696560),(41,34602981)]
private def b0wq : List (ℤ × Form) := [(134250237194547387203258941440,NonzeroSquareRowTable.r0.form),(22375039532424564533876490240,NonzeroSquareRowTable.r1.form),(165609599570397691820100,NonzeroSquareRowTable.r5.form),(779041846361976437385115729920,NonzeroSquareRowTable.r6.form),(89500158129698258135505960960,NonzeroSquareRowTable.r10.form),(-435491601732503807348430,NonzeroSquareRowTable.r11.form),(-64015501591943448640470,NonzeroSquareRowTable.r12.form),(85354002122591264853960,NonzeroSquareRowTable.r13.form),(-82804878754084986814464,NonzeroSquareRowTable.r14.form),(186948100101045508033590,NonzeroSquareRowTable.r15.form),(307331496272755148482800,NonzeroSquareRowTable.r16.form),(50337010877158229735716,NonzeroSquareRowTable.r17.form),(50336685026107050508996,NonzeroSquareRowTable.r18.form),(113537949412474360758330,NonzeroSquareRowTable.r20.form),(52071650157923331061770,NonzeroSquareRowTable.r21.form),(52071650157923331061770,NonzeroSquareRowTable.r22.form),(-42677001061295632426980,NonzeroSquareRowTable.r23.form),(10669250265323908106745,NonzeroSquareRowTable.r25.form),(-61466299254551029696560,NonzeroSquareRowTable.r26.form),(21338500530647816213490,NonzeroSquareRowTable.r27.form),(10669250265323908106745,NonzeroSquareRowTable.r28.form),(10669250265323908106745,NonzeroSquareRowTable.r29.form),(122932598509102059393120,NonzeroSquareRowTable.r30.form),(10669250265323908106745,NonzeroSquareRowTable.r31.form),(82804799785198845910050,NonzeroSquareRowTable.r35.form),(61466299254551029696560,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 7073173941333038273406548963 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(0,98092068850136575377408),(1,32697356283378858459136),(2,49046034425068287688704),(3,49046034425068287688704),(6,127006015275610398523392),(7,14437412246585755041792),(8,91861253649935735193600),(9,8174339070844714614784),(11,-107335130751489150),(12,-53658237980233350),(13,34153713115195540),(15,38978286127303670),(17,47084245600),(20,3897828612730367),(21,3897828612730367),(22,3897828612730367),(23,-7795657225460734),(24,-15591314450921468),(25,15591314450921468),(27,7795657225460734),(28,15591314450921468),(29,15591314450921468),(32,15591314450921468),(36,7795657225460734),(41,5)]
private def b0wq : List (ℤ × Form) := [(98092068850136575377408,NonzeroSquareRowTable.r0.form),(32697356283378858459136,NonzeroSquareRowTable.r1.form),(49046034425068287688704,NonzeroSquareRowTable.r2.form),(49046034425068287688704,NonzeroSquareRowTable.r3.form),(127006015275610398523392,NonzeroSquareRowTable.r6.form),(14437412246585755041792,NonzeroSquareRowTable.r7.form),(91861253649935735193600,NonzeroSquareRowTable.r8.form),(8174339070844714614784,NonzeroSquareRowTable.r9.form),(-107335130751489150,NonzeroSquareRowTable.r11.form),(-53658237980233350,NonzeroSquareRowTable.r12.form),(34153713115195540,NonzeroSquareRowTable.r13.form),(38978286127303670,NonzeroSquareRowTable.r15.form),(47084245600,NonzeroSquareRowTable.r17.form),(3897828612730367,NonzeroSquareRowTable.r20.form),(3897828612730367,NonzeroSquareRowTable.r21.form),(3897828612730367,NonzeroSquareRowTable.r22.form),(-7795657225460734,NonzeroSquareRowTable.r23.form),(-15591314450921468,NonzeroSquareRowTable.r24.form),(15591314450921468,NonzeroSquareRowTable.r25.form),(7795657225460734,NonzeroSquareRowTable.r27.form),(15591314450921468,NonzeroSquareRowTable.r28.form),(15591314450921468,NonzeroSquareRowTable.r29.form),(15591314450921468,NonzeroSquareRowTable.r32.form),(7795657225460734,NonzeroSquareRowTable.r36.form),(5,NonzeroSquareRowTable.r41.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 5342480326254701920340 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(0,613245117960058241508253368320),(1,171870241156465847704179703808),(2,208988164489368422358412427264),(3,208988164489368422358412427264),(5,308614659582765105903300),(6,1652512918180143917614529249280),(10,60516471157758123741481533440),(11,-1080397623128987388192550),(12,-292418059330014343980910),(13,456326294075484245737368),(14,-154307476950460150054912),(15,417895780624592492935238),(16,495288296245106825116832),(17,1336272953035725120),(20,104480668564783712629534),(21,149506877314338878549246),(22,104480668564783712629534),(23,-28856502131346761580220),(25,81954117372734950878229),(26,-90052417499110331839424),(27,64254912292272221112226),(28,81954117372734950878229),(29,81954117372734950878229),(30,180104834998220663678848),(31,81954117372734950878229),(34,45026208749555165919712),(35,154307329791382552951650),(42,73400267)]
private def b0wq : List (ℤ × Form) := [(613245117960058241508253368320,NonzeroSquareRowTable.r0.form),(171870241156465847704179703808,NonzeroSquareRowTable.r1.form),(208988164489368422358412427264,NonzeroSquareRowTable.r2.form),(208988164489368422358412427264,NonzeroSquareRowTable.r3.form),(308614659582765105903300,NonzeroSquareRowTable.r5.form),(1652512918180143917614529249280,NonzeroSquareRowTable.r6.form),(60516471157758123741481533440,NonzeroSquareRowTable.r10.form),(-1080397623128987388192550,NonzeroSquareRowTable.r11.form),(-292418059330014343980910,NonzeroSquareRowTable.r12.form),(456326294075484245737368,NonzeroSquareRowTable.r13.form),(-154307476950460150054912,NonzeroSquareRowTable.r14.form),(417895780624592492935238,NonzeroSquareRowTable.r15.form),(495288296245106825116832,NonzeroSquareRowTable.r16.form),(1336272953035725120,NonzeroSquareRowTable.r17.form),(104480668564783712629534,NonzeroSquareRowTable.r20.form),(149506877314338878549246,NonzeroSquareRowTable.r21.form),(104480668564783712629534,NonzeroSquareRowTable.r22.form),(-28856502131346761580220,NonzeroSquareRowTable.r23.form),(81954117372734950878229,NonzeroSquareRowTable.r25.form),(-90052417499110331839424,NonzeroSquareRowTable.r26.form),(64254912292272221112226,NonzeroSquareRowTable.r27.form),(81954117372734950878229,NonzeroSquareRowTable.r28.form),(81954117372734950878229,NonzeroSquareRowTable.r29.form),(180104834998220663678848,NonzeroSquareRowTable.r30.form),(81954117372734950878229,NonzeroSquareRowTable.r31.form),(45026208749555165919712,NonzeroSquareRowTable.r34.form),(154307329791382552951650,NonzeroSquareRowTable.r35.form),(73400267,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 230290557643831630180452687 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(0,19618411568394487726080),(1,6539470522798162575360),(2,9809205784197243863040),(3,9809205784197243863040),(6,25401218635228891840512),(7,2887500555972532764672),(8,18372985047255162552320),(9,1634867630699540643840),(11,-21467032529651346),(12,-10731655180152426),(13,6830390723579240),(15,7795656350610450),(17,18205287360),(20,779565635061045),(21,779565635061045),(22,779565635061045),(23,-1559131270122090),(24,-3118262540244180),(25,3118262540244180),(27,1559131270122090),(28,3118262540244180),(29,3118262540244180),(32,3118262540244180),(36,1559131270122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(19618411568394487726080,NonzeroSquareRowTable.r0.form),(6539470522798162575360,NonzeroSquareRowTable.r1.form),(9809205784197243863040,NonzeroSquareRowTable.r2.form),(9809205784197243863040,NonzeroSquareRowTable.r3.form),(25401218635228891840512,NonzeroSquareRowTable.r6.form),(2887500555972532764672,NonzeroSquareRowTable.r7.form),(18372985047255162552320,NonzeroSquareRowTable.r8.form),(1634867630699540643840,NonzeroSquareRowTable.r9.form),(-21467032529651346,NonzeroSquareRowTable.r11.form),(-10731655180152426,NonzeroSquareRowTable.r12.form),(6830390723579240,NonzeroSquareRowTable.r13.form),(7795656350610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(779565635061045,NonzeroSquareRowTable.r20.form),(779565635061045,NonzeroSquareRowTable.r21.form),(779565635061045,NonzeroSquareRowTable.r22.form),(-1559131270122090,NonzeroSquareRowTable.r23.form),(-3118262540244180,NonzeroSquareRowTable.r24.form),(3118262540244180,NonzeroSquareRowTable.r25.form),(1559131270122090,NonzeroSquareRowTable.r27.form),(3118262540244180,NonzeroSquareRowTable.r28.form),(3118262540244180,NonzeroSquareRowTable.r29.form),(3118262540244180,NonzeroSquareRowTable.r32.form),(1559131270122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 1068554738114269146708 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(0,134249700327317744673915666432),(1,22374950054552957445652611072),(5,165609636277266211862700),(6,779041758935864287230469079040),(10,89499800218211829782610444288),(11,-435491304046240821792786),(12,-64015245593699333512266),(13,85353660791599111349688),(14,-82804897107536750051328),(15,186948051475165989700122),(16,307332014703666640469640),(17,50333369836875811741744),(18,50332739879663194121584),(20,113538019608999769978314),(21,52071616668266441884386),(22,52071616668266441884386),(23,-42676830395799555674844),(25,10669207598949888918711),(26,-61466402940733328093928),(27,21338415197899777837422),(28,10669207598949888918711),(29,10669207598949888918711),(30,122932805881466656187856),(31,10669207598949888918711),(35,82804818138633105931350),(37,61466402940733328093928),(42,34602981)]
private def b0wq : List (ℤ × Form) := [(134249700327317744673915666432,NonzeroSquareRowTable.r0.form),(22374950054552957445652611072,NonzeroSquareRowTable.r1.form),(165609636277266211862700,NonzeroSquareRowTable.r5.form),(779041758935864287230469079040,NonzeroSquareRowTable.r6.form),(89499800218211829782610444288,NonzeroSquareRowTable.r10.form),(-435491304046240821792786,NonzeroSquareRowTable.r11.form),(-64015245593699333512266,NonzeroSquareRowTable.r12.form),(85353660791599111349688,NonzeroSquareRowTable.r13.form),(-82804897107536750051328,NonzeroSquareRowTable.r14.form),(186948051475165989700122,NonzeroSquareRowTable.r15.form),(307332014703666640469640,NonzeroSquareRowTable.r16.form),(50333369836875811741744,NonzeroSquareRowTable.r17.form),(50332739879663194121584,NonzeroSquareRowTable.r18.form),(113538019608999769978314,NonzeroSquareRowTable.r20.form),(52071616668266441884386,NonzeroSquareRowTable.r21.form),(52071616668266441884386,NonzeroSquareRowTable.r22.form),(-42676830395799555674844,NonzeroSquareRowTable.r23.form),(10669207598949888918711,NonzeroSquareRowTable.r25.form),(-61466402940733328093928,NonzeroSquareRowTable.r26.form),(21338415197899777837422,NonzeroSquareRowTable.r27.form),(10669207598949888918711,NonzeroSquareRowTable.r28.form),(10669207598949888918711,NonzeroSquareRowTable.r29.form),(122932805881466656187856,NonzeroSquareRowTable.r30.form),(10669207598949888918711,NonzeroSquareRowTable.r31.form),(82804818138633105931350,NonzeroSquareRowTable.r35.form),(61466402940733328093928,NonzeroSquareRowTable.r37.form),(34602981,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 7075516843781104793085994685 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(0,19618411568394487726080),(1,6539470522798162575360),(2,9809205784197243863040),(3,9809205784197243863040),(6,25401218635228891840512),(7,2887500555972532764672),(8,18372985047255162552320),(9,1634867630699540643840),(11,-21467032529651346),(12,-10731655180152426),(13,6830390723579240),(15,7795656350610450),(17,18205287360),(20,779565635061045),(21,779565635061045),(22,779565635061045),(23,-1559131270122090),(24,-3118262540244180),(25,3118262540244180),(27,1559131270122090),(28,3118262540244180),(29,3118262540244180),(32,3118262540244180),(36,1559131270122090),(42,1)]
private def b0wq : List (ℤ × Form) := [(19618411568394487726080,NonzeroSquareRowTable.r0.form),(6539470522798162575360,NonzeroSquareRowTable.r1.form),(9809205784197243863040,NonzeroSquareRowTable.r2.form),(9809205784197243863040,NonzeroSquareRowTable.r3.form),(25401218635228891840512,NonzeroSquareRowTable.r6.form),(2887500555972532764672,NonzeroSquareRowTable.r7.form),(18372985047255162552320,NonzeroSquareRowTable.r8.form),(1634867630699540643840,NonzeroSquareRowTable.r9.form),(-21467032529651346,NonzeroSquareRowTable.r11.form),(-10731655180152426,NonzeroSquareRowTable.r12.form),(6830390723579240,NonzeroSquareRowTable.r13.form),(7795656350610450,NonzeroSquareRowTable.r15.form),(18205287360,NonzeroSquareRowTable.r17.form),(779565635061045,NonzeroSquareRowTable.r20.form),(779565635061045,NonzeroSquareRowTable.r21.form),(779565635061045,NonzeroSquareRowTable.r22.form),(-1559131270122090,NonzeroSquareRowTable.r23.form),(-3118262540244180,NonzeroSquareRowTable.r24.form),(3118262540244180,NonzeroSquareRowTable.r25.form),(1559131270122090,NonzeroSquareRowTable.r27.form),(3118262540244180,NonzeroSquareRowTable.r28.form),(3118262540244180,NonzeroSquareRowTable.r29.form),(3118262540244180,NonzeroSquareRowTable.r32.form),(1559131270122090,NonzeroSquareRowTable.r36.form),(1,NonzeroSquareRowTable.r42.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 1068554738114269146708 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23

end nonzeroSquare
end ProximityPrize.SubmissionBinaryLower.BetaKernel
