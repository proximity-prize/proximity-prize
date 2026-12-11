import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaTerminalEasyFourth
section Merged_BetaKernelAlphaTerminalEasyFourth
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaTerminalEasyFourthRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r2 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r3 : Row := ⟨(n (-45000) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r11 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r13 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r14 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-2) z z)))), .eq⟩
def r15 : Row := ⟨(n 24 (n (-9) (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 4 (n (-2) z z) z) (n 4 z z)))), .le⟩
def r16 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r17 : Row := ⟨(n 1048576 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n (-4) z z)) (n 0 (n (-6) z z) (n 8 (n (-2) (n 1 z z) z) (n (-2) z z)))), .le⟩
def r18 : Row := ⟨(n 6291456 (n 0 (n (-32) (n 0 (n (-2) z z) z) (n (-4) (n (-3) z z) z)) (n 4 (n 0 (n (-5) z z) z) (n 4 z z))) (n 0 z (n 20 (n (-7) (n 2 z z) z) (n (-2) z z)))), .le⟩
def r19 : Row := ⟨(n (-5487588728946) (n 0 (n 0 (n (-72015) z z) z) (n (-72015) z z)) (n 1000000 (n (-72015) z z) (n (-1572315) z z))), .le⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n (-5516487024718) (n 0 z (n 1037101 z z)) (n 1000000 (n 1359185 z z) (n (-1782624) z z))), .le⟩
def r23 : Row := ⟨(n (-5516007071693) (n 0 (n 0 (n 1 z z) z) (n 1366210 z z)) (n 1000000 (n 2732539 z z) (n (-982379) z z))), .le⟩
def r24 : Row := ⟨(n (-5516401470995) (n 0 (n 0 (n 1 z z) z) (n 1369712 z z)) (n 1000000 (n 2739543 z z) (n (-879121) z z))), .le⟩
def r25 : Row := ⟨(n (-5517723157763) (n 0 (n 0 (n 1 z z) z) (n 1373455 z z)) (n 1000000 (n 2747029 z z) (n (-717267) z z))), .le⟩
def r26 : Row := ⟨(n 6291456 (n 0 (n (-32) (n 0 (n (-8) z z) z) (n (-4) (n 9 z z) z)) (n 4 (n 0 (n (-5) z z) z) (n 4 z z))) (n 0 z (n 26 (n (-7) (n 2 z z) z) (n (-2) z z)))), .le⟩
def r27 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
end AlphaTerminalEasyFourthRowTable
namespace terminalEasyFourth
open AlphaTerminalEasyFourthRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,23,24,25,26,27].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,21,23,24,25,26,27].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [20,22,23,24,25,26,27].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [21,22,23,24,25,26,27].contains i
def active (branch : Fin 4) : ℕ → Bool := ![active0, active1, active2, active3] branch
def Satisfies (branch : Fin 4) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(0,320056551736685),(3,2507934770485),(4,-311069643000000),(5,414670455270400),(7,9718838795400),(8,14569907999700),(9,38875355181600),(10,9718838795400),(11,-71271484499600),(12,32396129318000),(13,38875355181600),(14,51833806908800),(15,24305447181900),(17,3256313318600),(18,12147156795350),(19,34829008),(20,19437677590800),(24,276240635),(26,811294931850)]
private def b0wq : List (ℤ × Form) := [(320056551736685,AlphaTerminalEasyFourthRowTable.r0.form),(2507934770485,AlphaTerminalEasyFourthRowTable.r3.form),(-311069643000000,AlphaTerminalEasyFourthRowTable.r4.form),(414670455270400,AlphaTerminalEasyFourthRowTable.r5.form),(9718838795400,AlphaTerminalEasyFourthRowTable.r7.form),(14569907999700,AlphaTerminalEasyFourthRowTable.r8.form),(38875355181600,AlphaTerminalEasyFourthRowTable.r9.form),(9718838795400,AlphaTerminalEasyFourthRowTable.r10.form),(-71271484499600,AlphaTerminalEasyFourthRowTable.r11.form),(32396129318000,AlphaTerminalEasyFourthRowTable.r12.form),(38875355181600,AlphaTerminalEasyFourthRowTable.r13.form),(51833806908800,AlphaTerminalEasyFourthRowTable.r14.form),(24305447181900,AlphaTerminalEasyFourthRowTable.r15.form),(3256313318600,AlphaTerminalEasyFourthRowTable.r17.form),(12147156795350,AlphaTerminalEasyFourthRowTable.r18.form),(34829008,AlphaTerminalEasyFourthRowTable.r19.form),(19437677590800,AlphaTerminalEasyFourthRowTable.r20.form),(276240635,AlphaTerminalEasyFourthRowTable.r24.form),(811294931850,AlphaTerminalEasyFourthRowTable.r26.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 747397133739004207 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(0,320056551736685),(3,2507934770485),(4,-311069643000000),(5,414670455270400),(7,9718838795400),(8,14569907999700),(9,58313032772400),(11,-71271484499600),(12,32396129318000),(13,38875355181600),(14,51833806908800),(15,24305447181900),(17,3256313318600),(18,12147156795350),(19,34829008),(21,9718838795400),(24,276240635),(26,811294931850)]
private def b0wq : List (ℤ × Form) := [(320056551736685,AlphaTerminalEasyFourthRowTable.r0.form),(2507934770485,AlphaTerminalEasyFourthRowTable.r3.form),(-311069643000000,AlphaTerminalEasyFourthRowTable.r4.form),(414670455270400,AlphaTerminalEasyFourthRowTable.r5.form),(9718838795400,AlphaTerminalEasyFourthRowTable.r7.form),(14569907999700,AlphaTerminalEasyFourthRowTable.r8.form),(58313032772400,AlphaTerminalEasyFourthRowTable.r9.form),(-71271484499600,AlphaTerminalEasyFourthRowTable.r11.form),(32396129318000,AlphaTerminalEasyFourthRowTable.r12.form),(38875355181600,AlphaTerminalEasyFourthRowTable.r13.form),(51833806908800,AlphaTerminalEasyFourthRowTable.r14.form),(24305447181900,AlphaTerminalEasyFourthRowTable.r15.form),(3256313318600,AlphaTerminalEasyFourthRowTable.r17.form),(12147156795350,AlphaTerminalEasyFourthRowTable.r18.form),(34829008,AlphaTerminalEasyFourthRowTable.r19.form),(9718838795400,AlphaTerminalEasyFourthRowTable.r21.form),(276240635,AlphaTerminalEasyFourthRowTable.r24.form),(811294931850,AlphaTerminalEasyFourthRowTable.r26.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 747397133739004207 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(0,9605298525882),(2,7124802),(4,-7124802000000),(5,9912768000000),(7,232330500000),(8,387217500000),(9,929322000000),(10,232330500000),(11,-1703757000000),(12,774435000000),(13,929322000000),(14,1239096000000),(15,542104500000),(18,296866750000),(20,464661000000),(23,90651),(24,7034151),(26,12907250000),(27,1084937337222)]
private def b0wq : List (ℤ × Form) := [(9605298525882,AlphaTerminalEasyFourthRowTable.r0.form),(7124802,AlphaTerminalEasyFourthRowTable.r2.form),(-7124802000000,AlphaTerminalEasyFourthRowTable.r4.form),(9912768000000,AlphaTerminalEasyFourthRowTable.r5.form),(232330500000,AlphaTerminalEasyFourthRowTable.r7.form),(387217500000,AlphaTerminalEasyFourthRowTable.r8.form),(929322000000,AlphaTerminalEasyFourthRowTable.r9.form),(232330500000,AlphaTerminalEasyFourthRowTable.r10.form),(-1703757000000,AlphaTerminalEasyFourthRowTable.r11.form),(774435000000,AlphaTerminalEasyFourthRowTable.r12.form),(929322000000,AlphaTerminalEasyFourthRowTable.r13.form),(1239096000000,AlphaTerminalEasyFourthRowTable.r14.form),(542104500000,AlphaTerminalEasyFourthRowTable.r15.form),(296866750000,AlphaTerminalEasyFourthRowTable.r18.form),(464661000000,AlphaTerminalEasyFourthRowTable.r20.form),(90651,AlphaTerminalEasyFourthRowTable.r23.form),(7034151,AlphaTerminalEasyFourthRowTable.r24.form),(12907250000,AlphaTerminalEasyFourthRowTable.r26.form),(1084937337222,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 154525344507612 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(0,9605298525882),(2,7124802),(4,-7124802000000),(5,9912768000000),(7,232330500000),(8,387217500000),(9,1393983000000),(11,-1703757000000),(12,774435000000),(13,929322000000),(14,1239096000000),(15,542104500000),(18,296866750000),(21,232330500000),(23,90651),(24,7034151),(26,12907250000),(27,1084937337222)]
private def b0wq : List (ℤ × Form) := [(9605298525882,AlphaTerminalEasyFourthRowTable.r0.form),(7124802,AlphaTerminalEasyFourthRowTable.r2.form),(-7124802000000,AlphaTerminalEasyFourthRowTable.r4.form),(9912768000000,AlphaTerminalEasyFourthRowTable.r5.form),(232330500000,AlphaTerminalEasyFourthRowTable.r7.form),(387217500000,AlphaTerminalEasyFourthRowTable.r8.form),(1393983000000,AlphaTerminalEasyFourthRowTable.r9.form),(-1703757000000,AlphaTerminalEasyFourthRowTable.r11.form),(774435000000,AlphaTerminalEasyFourthRowTable.r12.form),(929322000000,AlphaTerminalEasyFourthRowTable.r13.form),(1239096000000,AlphaTerminalEasyFourthRowTable.r14.form),(542104500000,AlphaTerminalEasyFourthRowTable.r15.form),(296866750000,AlphaTerminalEasyFourthRowTable.r18.form),(232330500000,AlphaTerminalEasyFourthRowTable.r21.form),(90651,AlphaTerminalEasyFourthRowTable.r23.form),(7034151,AlphaTerminalEasyFourthRowTable.r24.form),(12907250000,AlphaTerminalEasyFourthRowTable.r26.form),(1084937337222,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 154525344507612 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
end terminalEasyFourth
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaTerminalEasyFourth

-- merged module BetaKernelAlphaTerminalEasyFourthRows
section Merged_BetaKernelAlphaTerminalEasyFourthRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalEasyFourth
open AlphaTerminalEasyFourthRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalEasyFourth.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalEasyFourth.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalEasyFourth.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (45000 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalEasyFourth.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalEasyFourth.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalEasyFourth.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433453 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalEasyFourth.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalEasyFourth.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalEasyFourth.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalEasyFourth.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalEasyFourth.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalEasyFourth.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalEasyFourth.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalEasyFourth.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalEasyFourth.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalEasyFourth.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalEasyFourth.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) ≥ (((4 : ℚ) * (x 6)) - ((2 : ℚ) * (x 5)) - ((3 : ℚ) * (x 4))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalEasyFourth.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((6291456 : ℚ) + ((-(32 : ℚ)) * (x 3)) + ((4 : ℚ) * (x 5)) + ((20 : ℚ) * (x 6)) + ((-(7 : ℚ)) * (x 10)) + ((-(4 : ℚ)) * (x 11)) + ((4 : ℚ) * (x 13)) + ((-(2 : ℚ)) * (x 14)) + ((-(2 : ℚ)) * (x 15)) + ((-(5 : ℚ)) * (x 17)) + ((2 : ℚ) * (x 18)) + ((-(3 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalEasyFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(5487588728946 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((-(72015 : ℚ)) * (x 4))) + ((-(72015 : ℚ)) * (x 5))) + ((-(1572315 : ℚ)) * (x 6))) + ((-(72015 : ℚ)) * (x 7))) ≤ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalEasyFourth.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalEasyFourth.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalEasyFourth.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((((((-(5516487024718 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((1359185 : ℚ) * (x 4))) + ((1037101 : ℚ) * (x 5))) + ((-(1782624 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalEasyFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((((((-(5516007071693 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2732539 : ℚ) * (x 4))) + ((1366210 : ℚ) * (x 5))) + ((-(982379 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalEasyFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((((((-(5516401470995 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2739543 : ℚ) * (x 4))) + ((1369712 : ℚ) * (x 5))) + ((-(879121 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalEasyFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((((((-(5517723157763 : ℚ)) + ((1000000 : ℚ) * (x 2))) + ((2747029 : ℚ) * (x 4))) + ((1373455 : ℚ) * (x 5))) + ((-(717267 : ℚ)) * (x 6))) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalEasyFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((((((((6291456 : ℚ) + ((-(32 : ℚ)) * (x 3))) + ((4 : ℚ) * (x 5))) + ((26 : ℚ) * (x 6))) + ((-(7 : ℚ)) * (x 10))) + ((-(4 : ℚ)) * (x 11))) + ((4 : ℚ) * (x 13))) + ((-(2 : ℚ)) * (x 14))) + ((-(8 : ℚ)) * (x 15))) + ((-(5 : ℚ)) * (x 17))) + ((2 : ℚ) * (x 18))) + ((9 : ℚ) * (x 19))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalEasyFourth.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalEasyFourth.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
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
  row26 : Predicate26 x
  row27 : Predicate27 x
def PriceFailure (x : ℕ → ℚ) : Prop := (Predicate19 x ∨ Predicate22 x) ∧ Predicate23 x ∧ Predicate24 x ∧ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate23 x) (pu1 : Predicate24 x) (pu2 : Predicate25 x) (e26 : Predicate26 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active0] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx pu0
  · exact predicate24 x hx pu1
  · exact predicate25 x hx pu2
  · exact predicate26 x hx e26
  · exact predicate27 x hx n1

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate19 x) (pu0 : Predicate23 x) (pu1 : Predicate24 x) (pu2 : Predicate25 x) (e26 : Predicate26 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active1] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
  · exact predicate23 x hx pu0
  · exact predicate24 x hx pu1
  · exact predicate25 x hx pu2
  · exact predicate26 x hx e26
  · exact predicate27 x hx n1

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate22 x) (pu0 : Predicate23 x) (pu1 : Predicate24 x) (pu2 : Predicate25 x) (e26 : Predicate26 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active2] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
  · exact predicate23 x hx pu0
  · exact predicate24 x hx pu1
  · exact predicate25 x hx pu2
  · exact predicate26 x hx e26
  · exact predicate27 x hx n1

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate22 x) (pu0 : Predicate23 x) (pu1 : Predicate24 x) (pu2 : Predicate25 x) (e26 : Predicate26 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active3] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
  · exact predicate23 x hx pu0
  · exact predicate24 x hx pu1
  · exact predicate25 x hx pu2
  · exact predicate26 x hx e26
  · exact predicate27 x hx n1
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalEasyFourth.Holds x i.val by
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
  rcases rows0 with ⟨p|p, pu0, pu1, pu2⟩ <;> rcases rows1 with h|h
  · exact exclude_case0 x hx rows p pu0 pu1 pu2 source.row26 h source.row27
  · exact exclude_case1 x hx rows p pu0 pu1 pu2 source.row26 h source.row27
  · exact exclude_case2 x hx rows p pu0 pu1 pu2 source.row26 h source.row27
  · exact exclude_case3 x hx rows p pu0 pu1 pu2 source.row26 h source.row27
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalEasyFourth

end Merged_BetaKernelAlphaTerminalEasyFourthRows
