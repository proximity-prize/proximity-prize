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
def r4 : Row := ⟨(n (-45000) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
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
def r19 : Row := ⟨(n (-5487588728946) (n 0 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 1000000 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r22 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r23 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r25 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r26 : Row := ⟨(n (-5516487024718) (n 0 z (n 1037101 z z)) (n 1000000 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r27 : Row := ⟨(n (-5516007071693) (n 0 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 1000000 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r28 : Row := ⟨(n (-5516401470995) (n 0 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 1000000 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r29 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r30 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
end AlphaDiscriminantRowTable
namespace alphaDiscriminant
open AlphaDiscriminantRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,22,27,28,29].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,23,27,28,29].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,22,24,27,28,29].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,23,24,27,28,29].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,21,22,25,27,28,29].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,21,23,25,27,28,29].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,22,24,25,27,28,29].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,23,24,25,27,28,29].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,21,22,26,27,28,29].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [20,21,23,26,27,28,29].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,27,28,29].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [20,23,24,26,27,28,29].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [21,22,25,26,27,28,29].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [21,23,25,26,27,28,29].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [22,24,25,26,27,28,29].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [23,24,25,26,27,28,29].contains i
def active (branch : Fin 16) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15] branch
def Satisfies (branch : Fin 16) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(10,1438225000000),(11,1438225000000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(20,1438225000000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1438225000000,AlphaDiscriminantRowTable.r10.form),(1438225000000,AlphaDiscriminantRowTable.r11.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(1438225000000,AlphaDiscriminantRowTable.r20.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 30256422780327991 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(10,1438225000000),(11,1438225000000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(20,1438225000000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1438225000000,AlphaDiscriminantRowTable.r10.form),(1438225000000,AlphaDiscriminantRowTable.r11.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(1438225000000,AlphaDiscriminantRowTable.r20.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 30256422780327991 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(10,1438225000000),(11,1438225000000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(20,1438225000000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1438225000000,AlphaDiscriminantRowTable.r10.form),(1438225000000,AlphaDiscriminantRowTable.r11.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(1438225000000,AlphaDiscriminantRowTable.r20.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 30256422780327991 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(10,1438225000000),(11,1438225000000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(20,1438225000000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1438225000000,AlphaDiscriminantRowTable.r10.form),(1438225000000,AlphaDiscriminantRowTable.r11.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(1438225000000,AlphaDiscriminantRowTable.r20.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 30256422780327991 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(11,1797781250000),(12,359556250000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(21,359556250000),(25,1078668750000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1797781250000,AlphaDiscriminantRowTable.r11.form),(359556250000,AlphaDiscriminantRowTable.r12.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(359556250000,AlphaDiscriminantRowTable.r21.form),(1078668750000,AlphaDiscriminantRowTable.r25.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 30255703667827991 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,6659018895153),(2,162740469566),(4,42599056313),(5,-5465255000000),(6,6615835000000),(8,575290000000),(9,575290000000),(11,1797781250000),(12,359556250000),(14,575290000000),(15,143822500000),(16,143822500000),(18,287645000000),(19,591598),(21,359556250000),(25,1078668750000),(27,4873657)]
private def b0wq : List (ℤ × Form) := [(6659018895153,AlphaDiscriminantRowTable.r0.form),(162740469566,AlphaDiscriminantRowTable.r2.form),(42599056313,AlphaDiscriminantRowTable.r4.form),(-5465255000000,AlphaDiscriminantRowTable.r5.form),(6615835000000,AlphaDiscriminantRowTable.r6.form),(575290000000,AlphaDiscriminantRowTable.r8.form),(575290000000,AlphaDiscriminantRowTable.r9.form),(1797781250000,AlphaDiscriminantRowTable.r11.form),(359556250000,AlphaDiscriminantRowTable.r12.form),(575290000000,AlphaDiscriminantRowTable.r14.form),(143822500000,AlphaDiscriminantRowTable.r15.form),(143822500000,AlphaDiscriminantRowTable.r16.form),(287645000000,AlphaDiscriminantRowTable.r18.form),(591598,AlphaDiscriminantRowTable.r19.form),(359556250000,AlphaDiscriminantRowTable.r21.form),(1078668750000,AlphaDiscriminantRowTable.r25.form),(4873657,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 30255703667827991 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,1850478628732859205),(4,10330245917716605),(5,-1496521959619000000),(6,1839986015925000000),(8,122665734395000000),(11,417063496943000000),(12,196265175032000000),(13,-147198881274000000),(15,36799720318500000),(16,36799720318500000),(17,49066293758000000),(18,73599440637000000),(19,143464541764),(22,147198881274000000),(24,61332867197500000),(25,306664335987500000),(27,851332674150),(28,501724743705)]
private def b0wq : List (ℤ × Form) := [(1850478628732859205,AlphaDiscriminantRowTable.r0.form),(10330245917716605,AlphaDiscriminantRowTable.r4.form),(-1496521959619000000,AlphaDiscriminantRowTable.r5.form),(1839986015925000000,AlphaDiscriminantRowTable.r6.form),(122665734395000000,AlphaDiscriminantRowTable.r8.form),(417063496943000000,AlphaDiscriminantRowTable.r11.form),(196265175032000000,AlphaDiscriminantRowTable.r12.form),(-147198881274000000,AlphaDiscriminantRowTable.r13.form),(36799720318500000,AlphaDiscriminantRowTable.r15.form),(36799720318500000,AlphaDiscriminantRowTable.r16.form),(49066293758000000,AlphaDiscriminantRowTable.r17.form),(73599440637000000,AlphaDiscriminantRowTable.r18.form),(143464541764,AlphaDiscriminantRowTable.r19.form),(147198881274000000,AlphaDiscriminantRowTable.r22.form),(61332867197500000,AlphaDiscriminantRowTable.r24.form),(306664335987500000,AlphaDiscriminantRowTable.r25.form),(851332674150,AlphaDiscriminantRowTable.r27.form),(501724743705,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 6266461263750906401831 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,1850478628732859205),(4,10330245917716605),(5,-1496521959619000000),(6,1839986015925000000),(8,122665734395000000),(9,147198881274000000),(11,417063496943000000),(12,122665734395000000),(13,-147198881274000000),(15,36799720318500000),(16,36799720318500000),(17,49066293758000000),(18,73599440637000000),(19,143464541764),(23,73599440637000000),(24,61332867197500000),(25,306664335987500000),(27,851332674150),(28,501724743705)]
private def b0wq : List (ℤ × Form) := [(1850478628732859205,AlphaDiscriminantRowTable.r0.form),(10330245917716605,AlphaDiscriminantRowTable.r4.form),(-1496521959619000000,AlphaDiscriminantRowTable.r5.form),(1839986015925000000,AlphaDiscriminantRowTable.r6.form),(122665734395000000,AlphaDiscriminantRowTable.r8.form),(147198881274000000,AlphaDiscriminantRowTable.r9.form),(417063496943000000,AlphaDiscriminantRowTable.r11.form),(122665734395000000,AlphaDiscriminantRowTable.r12.form),(-147198881274000000,AlphaDiscriminantRowTable.r13.form),(36799720318500000,AlphaDiscriminantRowTable.r15.form),(36799720318500000,AlphaDiscriminantRowTable.r16.form),(49066293758000000,AlphaDiscriminantRowTable.r17.form),(73599440637000000,AlphaDiscriminantRowTable.r18.form),(143464541764,AlphaDiscriminantRowTable.r19.form),(73599440637000000,AlphaDiscriminantRowTable.r23.form),(61332867197500000,AlphaDiscriminantRowTable.r24.form),(306664335987500000,AlphaDiscriminantRowTable.r25.form),(851332674150,AlphaDiscriminantRowTable.r27.form),(501724743705,AlphaDiscriminantRowTable.r28.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 6266461263750906401831 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(10,4001225000000),(11,4001225000000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(20,4001225000000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(4001225000000,AlphaDiscriminantRowTable.r10.form),(4001225000000,AlphaDiscriminantRowTable.r11.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(4001225000000,AlphaDiscriminantRowTable.r20.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 42094953217352110 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(10,4001225000000),(11,4001225000000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(20,4001225000000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(4001225000000,AlphaDiscriminantRowTable.r10.form),(4001225000000,AlphaDiscriminantRowTable.r11.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(4001225000000,AlphaDiscriminantRowTable.r20.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 42094953217352110 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(10,4001225000000),(11,4001225000000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(20,4001225000000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(4001225000000,AlphaDiscriminantRowTable.r10.form),(4001225000000,AlphaDiscriminantRowTable.r11.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(4001225000000,AlphaDiscriminantRowTable.r20.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 42094953217352110 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(10,4001225000000),(11,4001225000000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(20,4001225000000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(4001225000000,AlphaDiscriminantRowTable.r10.form),(4001225000000,AlphaDiscriminantRowTable.r11.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(4001225000000,AlphaDiscriminantRowTable.r20.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 42094953217352110 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(11,5001531250000),(12,1000306250000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(21,1000306250000),(25,3000918750000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(5001531250000,AlphaDiscriminantRowTable.r11.form),(1000306250000,AlphaDiscriminantRowTable.r12.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(1000306250000,AlphaDiscriminantRowTable.r21.form),(3000918750000,AlphaDiscriminantRowTable.r25.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 42092952604852110 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(0,21308526223199),(1,1927822343459),(3,13869856),(5,-15204655000000),(6,18405635000000),(8,1600490000000),(9,1600490000000),(11,5001531250000),(12,1000306250000),(14,1600490000000),(15,400122500000),(16,400122500000),(18,800245000000),(21,1000306250000),(25,3000918750000),(26,1334799),(27,13869856)]
private def b0wq : List (ℤ × Form) := [(21308526223199,AlphaDiscriminantRowTable.r0.form),(1927822343459,AlphaDiscriminantRowTable.r1.form),(13869856,AlphaDiscriminantRowTable.r3.form),(-15204655000000,AlphaDiscriminantRowTable.r5.form),(18405635000000,AlphaDiscriminantRowTable.r6.form),(1600490000000,AlphaDiscriminantRowTable.r8.form),(1600490000000,AlphaDiscriminantRowTable.r9.form),(5001531250000,AlphaDiscriminantRowTable.r11.form),(1000306250000,AlphaDiscriminantRowTable.r12.form),(1600490000000,AlphaDiscriminantRowTable.r14.form),(400122500000,AlphaDiscriminantRowTable.r15.form),(400122500000,AlphaDiscriminantRowTable.r16.form),(800245000000,AlphaDiscriminantRowTable.r18.form),(1000306250000,AlphaDiscriminantRowTable.r21.form),(3000918750000,AlphaDiscriminantRowTable.r25.form),(1334799,AlphaDiscriminantRowTable.r26.form),(13869856,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 42092952604852110 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(0,91684879),(1,8338810),(2,74881),(3,61),(5,-61000000),(6,75000000),(8,5000000),(11,17000000),(12,8000000),(13,-6000000),(15,1500000),(16,1500000),(17,2000000),(18,3000000),(22,6000000),(24,2500000),(25,12500000),(27,61)]
private def b0wq : List (ℤ × Form) := [(91684879,AlphaDiscriminantRowTable.r0.form),(8338810,AlphaDiscriminantRowTable.r1.form),(74881,AlphaDiscriminantRowTable.r2.form),(61,AlphaDiscriminantRowTable.r3.form),(-61000000,AlphaDiscriminantRowTable.r5.form),(75000000,AlphaDiscriminantRowTable.r6.form),(5000000,AlphaDiscriminantRowTable.r8.form),(17000000,AlphaDiscriminantRowTable.r11.form),(8000000,AlphaDiscriminantRowTable.r12.form),(-6000000,AlphaDiscriminantRowTable.r13.form),(1500000,AlphaDiscriminantRowTable.r15.form),(1500000,AlphaDiscriminantRowTable.r16.form),(2000000,AlphaDiscriminantRowTable.r17.form),(3000000,AlphaDiscriminantRowTable.r18.form),(6000000,AlphaDiscriminantRowTable.r22.form),(2500000,AlphaDiscriminantRowTable.r24.form),(12500000,AlphaDiscriminantRowTable.r25.form),(61,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 116258126727 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(0,91684879),(1,8338810),(2,74881),(3,61),(5,-61000000),(6,75000000),(8,5000000),(9,6000000),(11,17000000),(12,5000000),(13,-6000000),(15,1500000),(16,1500000),(17,2000000),(18,3000000),(23,3000000),(24,2500000),(25,12500000),(27,61)]
private def b0wq : List (ℤ × Form) := [(91684879,AlphaDiscriminantRowTable.r0.form),(8338810,AlphaDiscriminantRowTable.r1.form),(74881,AlphaDiscriminantRowTable.r2.form),(61,AlphaDiscriminantRowTable.r3.form),(-61000000,AlphaDiscriminantRowTable.r5.form),(75000000,AlphaDiscriminantRowTable.r6.form),(5000000,AlphaDiscriminantRowTable.r8.form),(6000000,AlphaDiscriminantRowTable.r9.form),(17000000,AlphaDiscriminantRowTable.r11.form),(5000000,AlphaDiscriminantRowTable.r12.form),(-6000000,AlphaDiscriminantRowTable.r13.form),(1500000,AlphaDiscriminantRowTable.r15.form),(1500000,AlphaDiscriminantRowTable.r16.form),(2000000,AlphaDiscriminantRowTable.r17.form),(3000000,AlphaDiscriminantRowTable.r18.form),(3000000,AlphaDiscriminantRowTable.r23.form),(2500000,AlphaDiscriminantRowTable.r24.form),(12500000,AlphaDiscriminantRowTable.r25.form),(61,AlphaDiscriminantRowTable.r27.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 116258126727 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (45000 : ℚ))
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
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433453 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(5487588728946 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((-(72015 : ℚ)) * (x 4))) + ((-(72015 : ℚ)) * (x 5))) + ((-(1572315 : ℚ)) * (x 6))) + ((-(72015 : ℚ)) * (x 7))) ≤ (0 : ℚ))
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
def Predicate26 (x : ℕ → ℚ) : Prop := ((((((-(5516487024718 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((1359185 : ℚ) * (x 4))) + ((1037101 : ℚ) * (x 5))) + ((-(1782624 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaDiscriminant.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(5516007071693 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2732539 : ℚ) * (x 4))) + ((1366210 : ℚ) * (x 5))) + ((-(982379 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaDiscriminant.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(5516401470995 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2739543 : ℚ) * (x 4))) + ((1369712 : ℚ) * (x 5))) + ((-(879121 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaDiscriminant.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaDiscriminant.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def PriceFailure (x : ℕ → ℚ) : Prop := (Predicate19 x ∨ Predicate26 x) ∧ Predicate27 x ∧ Predicate28 x ∧ Predicate29 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate25 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate23 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active0] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active1] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active2] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active3] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active4] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active5] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active6] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active7] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active8] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active9] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active10] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate20 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active11] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active12] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate21 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active13] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx v
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate22 x) : False := by
  apply BetaKernel.alphaDiscriminant.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active14] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2

private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaDiscriminant.Holds x i)
    (p : Predicate26 x) (pu0 : Predicate27 x) (pu1 : Predicate28 x) (pu2 : Predicate29 x) (h : Predicate25 x) (u : Predicate24 x) (v : Predicate23 x) : False := by
  apply BetaKernel.alphaDiscriminant.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaDiscriminant.active15] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx v
  · exact predicate24 x hx u
  · exact predicate25 x hx h
  · exact predicate26 x hx p
  · exact predicate27 x hx pu0
  · exact predicate28 x hx pu1
  · exact predicate29 x hx pu2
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
  rcases rows0 with ⟨p|p, pu0, pu1, pu2⟩ <;> rcases rows1 with h|h <;> rcases rows2 with u|u <;> rcases rows3 with v|v
  · exact exclude_case0 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case1 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case2 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case3 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case4 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case5 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case6 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case7 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case8 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case9 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case10 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case11 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case12 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case13 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case14 x hx rows p pu0 pu1 pu2 h u v
  · exact exclude_case15 x hx rows p pu0 pu1 pu2 h u v
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminant

end Merged_BetaKernelAlphaDiscriminantRows
