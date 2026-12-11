import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelFlatWronskian
section Merged_BetaKernelFlatWronskian
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace FlatWronskianRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-45000) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r8 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r9 : Row := ⟨(n 3 (n (-2) (n 0 z (n 2 z z)) z) (n 0 z (n 0 (n 1 z z) z))), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r12 : Row := ⟨(n 2097152 (n 0 (n (-8) z (n 1 z z)) (n 0 (n (-2) z z) z)) (n 0 (n 0 (n (-2) z z) z) (n 2 z z))), .le⟩
def r13 : Row := ⟨(n (-5487588728946) (n 0 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 1000000 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r14 : Row := ⟨(n 4 (n (-1) (n 0 z (n (-1) z z)) (n 0 (n 1 z z) z)) z), .le⟩
def r15 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) z) (n 0 (n 0 (n (-5) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 2097152 (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-4) z z) z) z)), .le⟩
def r17 : Row := ⟨(n 2 (n 0 (n 0 z (n (-2) z z)) (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z))), .le⟩
def r18 : Row := ⟨(n (-5516487024718) (n 0 z (n 1037101 z z)) (n 1000000 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r19 : Row := ⟨(n (-5516007071693) (n 0 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 1000000 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r20 : Row := ⟨(n (-5516401470995) (n 0 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 1000000 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r21 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r22 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
end FlatWronskianRowTable
namespace flatWronskian
open FlatWronskianRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 13) || [13,14,15,19,20,21].contains i
def active1 (i : ℕ) : Bool := (i < 13) || [13,14,16,19,20,21].contains i
def active2 (i : ℕ) : Bool := (i < 13) || [13,15,17,19,20,21].contains i
def active3 (i : ℕ) : Bool := (i < 13) || [13,16,17,19,20,21].contains i
def active4 (i : ℕ) : Bool := (i < 13) || [14,15,18,19,20,21].contains i
def active5 (i : ℕ) : Bool := (i < 13) || [14,16,18,19,20,21].contains i
def active6 (i : ℕ) : Bool := (i < 13) || [15,17,18,19,20,21].contains i
def active7 (i : ℕ) : Bool := (i < 13) || [16,17,18,19,20,21].contains i
def active (branch : Fin 8) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7] branch
def Satisfies (branch : Fin 8) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 13
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,7008610512762),(2,1079614016660),(3,1149356233862),(4,-6070974000000),(5,6938256000000),(7,2168205000000),(9,433641000000),(10,1734564000000),(12,867282000000),(13,968511),(14,1734564000000),(21,5102463)]
private def b0wq : List (ℤ × Form) := [(7008610512762,FlatWronskianRowTable.r0.form),(1079614016660,FlatWronskianRowTable.r2.form),(1149356233862,FlatWronskianRowTable.r3.form),(-6070974000000,FlatWronskianRowTable.r4.form),(6938256000000,FlatWronskianRowTable.r5.form),(2168205000000,FlatWronskianRowTable.r7.form),(433641000000,FlatWronskianRowTable.r9.form),(1734564000000,FlatWronskianRowTable.r10.form),(867282000000,FlatWronskianRowTable.r12.form),(968511,FlatWronskianRowTable.r13.form),(1734564000000,FlatWronskianRowTable.r14.form),(5102463,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 127701497426120325 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,7008610512762),(2,1079614016660),(3,1149356233862),(4,-6070974000000),(5,6938256000000),(7,2168205000000),(9,433641000000),(10,1734564000000),(12,867282000000),(13,968511),(14,1734564000000),(21,5102463)]
private def b0wq : List (ℤ × Form) := [(7008610512762,FlatWronskianRowTable.r0.form),(1079614016660,FlatWronskianRowTable.r2.form),(1149356233862,FlatWronskianRowTable.r3.form),(-6070974000000,FlatWronskianRowTable.r4.form),(6938256000000,FlatWronskianRowTable.r5.form),(2168205000000,FlatWronskianRowTable.r7.form),(433641000000,FlatWronskianRowTable.r9.form),(1734564000000,FlatWronskianRowTable.r10.form),(867282000000,FlatWronskianRowTable.r12.form),(968511,FlatWronskianRowTable.r13.form),(1734564000000,FlatWronskianRowTable.r14.form),(5102463,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 127701497426120325 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,1007116818966),(2,163642502380),(3,173297036266),(4,-867282000000),(5,997374300000),(9,162615375000),(10,271025625000),(12,108410250000),(13,134073),(15,10841025000),(17,216820500000),(21,733209)]
private def b0wq : List (ℤ × Form) := [(1007116818966,FlatWronskianRowTable.r0.form),(163642502380,FlatWronskianRowTable.r2.form),(173297036266,FlatWronskianRowTable.r3.form),(-867282000000,FlatWronskianRowTable.r4.form),(997374300000,FlatWronskianRowTable.r5.form),(162615375000,FlatWronskianRowTable.r9.form),(271025625000,FlatWronskianRowTable.r10.form),(108410250000,FlatWronskianRowTable.r12.form),(134073,FlatWronskianRowTable.r13.form),(10841025000,FlatWronskianRowTable.r15.form),(216820500000,FlatWronskianRowTable.r17.form),(733209,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 7960445883851475 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,4377908622186),(2,731078676980),(3,772194830486),(4,-3758222000000),(5,4336410000000),(9,722735000000),(10,1156376000000),(12,433641000000),(13,570983),(16,72273500000),(17,939555500000),(21,3187239)]
private def b0wq : List (ℤ × Form) := [(4377908622186,FlatWronskianRowTable.r0.form),(731078676980,FlatWronskianRowTable.r2.form),(772194830486,FlatWronskianRowTable.r3.form),(-3758222000000,FlatWronskianRowTable.r4.form),(4336410000000,FlatWronskianRowTable.r5.form),(722735000000,FlatWronskianRowTable.r9.form),(1156376000000,FlatWronskianRowTable.r10.form),(433641000000,FlatWronskianRowTable.r12.form),(570983,FlatWronskianRowTable.r13.form),(72273500000,FlatWronskianRowTable.r16.form),(939555500000,FlatWronskianRowTable.r17.form),(3187239,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 10502762510969725 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,33687609),(2,3020890),(3,3020869),(4,-21000000),(5,24000000),(7,7500000),(9,1500000),(10,6000000),(11,4842555),(12,3000000),(14,6000000),(21,21)]
private def b0wq : List (ℤ × Form) := [(33687609,FlatWronskianRowTable.r0.form),(3020890,FlatWronskianRowTable.r2.form),(3020869,FlatWronskianRowTable.r3.form),(-21000000,FlatWronskianRowTable.r4.form),(24000000,FlatWronskianRowTable.r5.form),(7500000,FlatWronskianRowTable.r7.form),(1500000,FlatWronskianRowTable.r9.form),(6000000,FlatWronskianRowTable.r10.form),(4842555,FlatWronskianRowTable.r11.form),(3000000,FlatWronskianRowTable.r12.form),(6000000,FlatWronskianRowTable.r14.form),(21,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 383743081977 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,33687609),(2,3020890),(3,3020869),(4,-21000000),(5,24000000),(7,7500000),(9,1500000),(10,6000000),(11,4842555),(12,3000000),(14,6000000),(21,21)]
private def b0wq : List (ℤ × Form) := [(33687609,FlatWronskianRowTable.r0.form),(3020890,FlatWronskianRowTable.r2.form),(3020869,FlatWronskianRowTable.r3.form),(-21000000,FlatWronskianRowTable.r4.form),(24000000,FlatWronskianRowTable.r5.form),(7500000,FlatWronskianRowTable.r7.form),(1500000,FlatWronskianRowTable.r9.form),(6000000,FlatWronskianRowTable.r10.form),(4842555,FlatWronskianRowTable.r11.form),(3000000,FlatWronskianRowTable.r12.form),(6000000,FlatWronskianRowTable.r14.form),(21,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 383743081977 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,4791087),(2,467270),(3,467267),(4,-3000000),(5,3450000),(9,562500),(10,937500),(11,670365),(12,375000),(15,37500),(17,750000),(21,3)]
private def b0wq : List (ℤ × Form) := [(4791087,FlatWronskianRowTable.r0.form),(467270,FlatWronskianRowTable.r2.form),(467267,FlatWronskianRowTable.r3.form),(-3000000,FlatWronskianRowTable.r4.form),(3450000,FlatWronskianRowTable.r5.form),(562500,FlatWronskianRowTable.r9.form),(937500,FlatWronskianRowTable.r10.form),(670365,FlatWronskianRowTable.r11.form),(375000,FlatWronskianRowTable.r12.form),(37500,FlatWronskianRowTable.r15.form),(750000,FlatWronskianRowTable.r17.form),(3,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 19508586711 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,20711377),(2,2108170),(3,2108157),(4,-13000000),(5,15000000),(9,2500000),(10,4000000),(11,2854915),(12,1500000),(16,250000),(17,3250000),(21,13)]
private def b0wq : List (ℤ × Form) := [(20711377,FlatWronskianRowTable.r0.form),(2108170,FlatWronskianRowTable.r2.form),(2108157,FlatWronskianRowTable.r3.form),(-13000000,FlatWronskianRowTable.r4.form),(15000000,FlatWronskianRowTable.r5.form),(2500000,FlatWronskianRowTable.r9.form),(4000000,FlatWronskianRowTable.r10.form),(2854915,FlatWronskianRowTable.r11.form),(1500000,FlatWronskianRowTable.r12.form),(250000,FlatWronskianRowTable.r16.form),(3250000,FlatWronskianRowTable.r17.form),(13,FlatWronskianRowTable.r21.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 2143884081 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
end flatWronskian
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelFlatWronskian

-- merged module BetaKernelFlatWronskianRows
section Merged_BetaKernelFlatWronskianRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian
open FlatWronskianRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.flatWronskian.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.flatWronskian.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.flatWronskian.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (45000 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.flatWronskian.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.flatWronskian.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.flatWronskian.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433453 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.flatWronskian.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.flatWronskian.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.flatWronskian.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.flatWronskian.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.flatWronskian.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.flatWronskian.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.flatWronskian.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := (((((((-(5487588728946 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((-(72015 : ℚ)) * (x 4))) + ((-(72015 : ℚ)) * (x 5))) + ((-(1572315 : ℚ)) * (x 6))) + ((-(72015 : ℚ)) * (x 7))) ≤ (0 : ℚ))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.flatWronskian.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.flatWronskian.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 8))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.flatWronskian.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) - ((4 : ℚ) * (x 8)) - ((12 : ℚ) * (x 3))) ≤ (x 9))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.flatWronskian.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.flatWronskian.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((-(5516487024718 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((1359185 : ℚ) * (x 4))) + ((1037101 : ℚ) * (x 5))) + ((-(1782624 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.flatWronskian.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(5516007071693 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2732539 : ℚ) * (x 4))) + ((1366210 : ℚ) * (x 5))) + ((-(982379 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.flatWronskian.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(5516401470995 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2739543 : ℚ) * (x 4))) + ((1369712 : ℚ) * (x 5))) + ((-(879121 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.flatWronskian.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.flatWronskian.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.flatWronskian.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := (Predicate13 x ∨ Predicate18 x) ∧ Predicate19 x ∧ Predicate20 x ∧ Predicate21 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate14 x ∨ Predicate17 x
def PolarLower (x : ℕ → ℚ) : Prop := Predicate15 x ∨ Predicate16 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case0.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active0] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case1.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active1] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case2.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active2] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate13 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case3.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active3] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate13 x hx p
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate14 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case4.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active4] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate15 x hx u
  · exact predicate18 x hx p
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate14 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case5.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active5] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate14 x hx h
  · exact predicate16 x hx u
  · exact predicate18 x hx p
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate17 x) (u : Predicate15 x) : False := by
  apply BetaKernel.flatWronskian.case6.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active6] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate15 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2

private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i)
    (p : Predicate18 x) (pu0 : Predicate19 x) (pu1 : Predicate20 x) (pu2 : Predicate21 x) (h : Predicate17 x) (u : Predicate16 x) : False := by
  apply BetaKernel.flatWronskian.case7.infeasible x hx
  intro i active
  simp [BetaKernel.flatWronskian.active7] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate16 x hx u
  · exact predicate17 x hx h
  · exact predicate18 x hx p
  · exact predicate19 x hx pu0
  · exact predicate20 x hx pu1
  · exact predicate21 x hx pu2
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (price : PriceFailure x) (companion : CompanionUpper x) (polar : PolarLower x) : False := by
  have rows : ∀ i, i<13 → BetaKernel.flatWronskian.Holds x i := by
    suffices proof : ∀ i : Fin 13, BetaKernel.flatWronskian.Holds x i.val by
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
  rcases price with ⟨p|p, pu0, pu1, pu2⟩ <;> rcases companion with h|h <;> rcases polar with u|u
  · exact exclude_case0 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case1 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case2 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case3 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case4 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case5 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case6 x hx rows p pu0 pu1 pu2 h u
  · exact exclude_case7 x hx rows p pu0 pu1 pu2 h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskian

end Merged_BetaKernelFlatWronskianRows
