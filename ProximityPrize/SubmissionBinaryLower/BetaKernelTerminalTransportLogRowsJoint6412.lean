import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLog
section Merged_BetaKernelTerminalTransportLog
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLogRowTableJoint6412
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
def r8 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r9 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r10 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r15 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r16 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-2) z z)))), .eq⟩
def r17 : Row := ⟨(n 24 (n (-9) (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 4 (n (-2) z z) z) (n 4 z z)))), .le⟩
def r18 : Row := ⟨(n 24117248 (n 0 (n 0 (n 16 z z) (n (-16) (n (-31) z z) z)) (n (-112) (n 0 (n (-24) z z) z) (n 16 z z))) (n 0 (n (-112) z z) (n 112 (n (-24) (n 7 z z) z) z))), .le⟩
def r19 : Row := ⟨(n 124404419 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n 0 (n (-472) z z) (n 6360 z z))), .lt⟩
def r20 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 z z)) (n 0 (n 0 (n 4 z z) z) (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 129647294 (n 0 (n 0 (n (-472) z z) z) (n (-472) z z)) (n (-1) (n (-472) z z) (n 6360 z z))), .lt⟩
def r23 : Row := ⟨(n (-698165851770936313454724) (n 0 (n 0 (n 337035478660 z z) z) (n 172062380156618848 z z)) (n 126549558239940942 (n 344137850645823496 z z) (n (-132226848912370408) z z))), .le⟩
def r24 : Row := ⟨(n (-698160439783144723142382) (n 0 (n 0 (n 814632428936 z z) z) (n 172062841376425386 z z)) (n 126549546194681346 (n 344138295487208242 z z) (n (-132207456342103400) z z))), .le⟩
def r25 : Row := ⟨(n (-1396331702883928609971498) (n 0 (n 0 (n 674070957320 z z) z) (n 344124760151087758 z z)) (n 253099116360621888 (n 688275700967334462 z z) (n (-264453697700131708) z z))), .le⟩
def r26 : Row := ⟨(n (-1396320878908345429346814) (n 0 (n 0 (n 1629264857872 z z) z) (n 344125682590700834 z z)) (n 253099092270102696 (n 688276590650103954 z z) (n (-264414912559597692) z z))), .le⟩
end TerminalTransportLogRowTableJoint6412
namespace terminalTransportLogJoint6412
open TerminalTransportLogRowTableJoint6412
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,21].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [20,22].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [21,22].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [20,23].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [21,23].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,24].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [21,24].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,25].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,25].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,26].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [21,26].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,65984),(4,2832),(6,-10384),(7,5192),(8,708),(10,1180),(11,472),(12,236),(13,-1416),(14,1829),(15,1180),(16,944),(17,236),(18,59),(19,8),(20,472)]
private def b0wq : List (ℤ × Form) := [(65984,TerminalTransportLogRowTableJoint6412.r2.form),(2832,TerminalTransportLogRowTableJoint6412.r4.form),(-10384,TerminalTransportLogRowTableJoint6412.r6.form),(5192,TerminalTransportLogRowTableJoint6412.r7.form),(708,TerminalTransportLogRowTableJoint6412.r8.form),(1180,TerminalTransportLogRowTableJoint6412.r10.form),(472,TerminalTransportLogRowTableJoint6412.r11.form),(236,TerminalTransportLogRowTableJoint6412.r12.form),(-1416,TerminalTransportLogRowTableJoint6412.r13.form),(1829,TerminalTransportLogRowTableJoint6412.r14.form),(1180,TerminalTransportLogRowTableJoint6412.r15.form),(944,TerminalTransportLogRowTableJoint6412.r16.form),(236,TerminalTransportLogRowTableJoint6412.r17.form),(59,TerminalTransportLogRowTableJoint6412.r18.form),(8,TerminalTransportLogRowTableJoint6412.r19.form),(472,TerminalTransportLogRowTableJoint6412.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 32664512 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,65984),(4,2832),(6,-10384),(7,5192),(8,708),(9,472),(10,1180),(11,472),(13,-1416),(14,1829),(15,1180),(16,944),(17,236),(18,59),(19,8),(21,236)]
private def b0wq : List (ℤ × Form) := [(65984,TerminalTransportLogRowTableJoint6412.r2.form),(2832,TerminalTransportLogRowTableJoint6412.r4.form),(-10384,TerminalTransportLogRowTableJoint6412.r6.form),(5192,TerminalTransportLogRowTableJoint6412.r7.form),(708,TerminalTransportLogRowTableJoint6412.r8.form),(472,TerminalTransportLogRowTableJoint6412.r9.form),(1180,TerminalTransportLogRowTableJoint6412.r10.form),(472,TerminalTransportLogRowTableJoint6412.r11.form),(-1416,TerminalTransportLogRowTableJoint6412.r13.form),(1829,TerminalTransportLogRowTableJoint6412.r14.form),(1180,TerminalTransportLogRowTableJoint6412.r15.form),(944,TerminalTransportLogRowTableJoint6412.r16.form),(236,TerminalTransportLogRowTableJoint6412.r17.form),(59,TerminalTransportLogRowTableJoint6412.r18.form),(8,TerminalTransportLogRowTableJoint6412.r19.form),(236,TerminalTransportLogRowTableJoint6412.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 32664512 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,263872),(4,11344),(5,32),(6,-41424),(7,20712),(8,2820),(10,4700),(11,1880),(12,940),(13,-5640),(14,7285),(15,4700),(16,3760),(17,940),(18,235),(20,1880),(22,32)]
private def b0wq : List (ℤ × Form) := [(263872,TerminalTransportLogRowTableJoint6412.r2.form),(11344,TerminalTransportLogRowTableJoint6412.r4.form),(32,TerminalTransportLogRowTableJoint6412.r5.form),(-41424,TerminalTransportLogRowTableJoint6412.r6.form),(20712,TerminalTransportLogRowTableJoint6412.r7.form),(2820,TerminalTransportLogRowTableJoint6412.r8.form),(4700,TerminalTransportLogRowTableJoint6412.r10.form),(1880,TerminalTransportLogRowTableJoint6412.r11.form),(940,TerminalTransportLogRowTableJoint6412.r12.form),(-5640,TerminalTransportLogRowTableJoint6412.r13.form),(7285,TerminalTransportLogRowTableJoint6412.r14.form),(4700,TerminalTransportLogRowTableJoint6412.r15.form),(3760,TerminalTransportLogRowTableJoint6412.r16.form),(940,TerminalTransportLogRowTableJoint6412.r17.form),(235,TerminalTransportLogRowTableJoint6412.r18.form),(1880,TerminalTransportLogRowTableJoint6412.r20.form),(32,TerminalTransportLogRowTableJoint6412.r22.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 130044360 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,263872),(4,11344),(5,32),(6,-41424),(7,20712),(8,2820),(9,1880),(10,4700),(11,1880),(13,-5640),(14,7285),(15,4700),(16,3760),(17,940),(18,235),(21,940),(22,32)]
private def b0wq : List (ℤ × Form) := [(263872,TerminalTransportLogRowTableJoint6412.r2.form),(11344,TerminalTransportLogRowTableJoint6412.r4.form),(32,TerminalTransportLogRowTableJoint6412.r5.form),(-41424,TerminalTransportLogRowTableJoint6412.r6.form),(20712,TerminalTransportLogRowTableJoint6412.r7.form),(2820,TerminalTransportLogRowTableJoint6412.r8.form),(1880,TerminalTransportLogRowTableJoint6412.r9.form),(4700,TerminalTransportLogRowTableJoint6412.r10.form),(1880,TerminalTransportLogRowTableJoint6412.r11.form),(-5640,TerminalTransportLogRowTableJoint6412.r13.form),(7285,TerminalTransportLogRowTableJoint6412.r14.form),(4700,TerminalTransportLogRowTableJoint6412.r15.form),(3760,TerminalTransportLogRowTableJoint6412.r16.form),(940,TerminalTransportLogRowTableJoint6412.r17.form),(235,TerminalTransportLogRowTableJoint6412.r18.form),(940,TerminalTransportLogRowTableJoint6412.r21.form),(32,TerminalTransportLogRowTableJoint6412.r22.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 130044360 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3


namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,732300946775909752),(1,43999130332778328),(2,115422409804509616),(3,92039292125847632),(5,-506198184778725384),(8,69027025197098916),(10,115045041995164860),(11,46018016798065944),(12,23009008399032972),(13,-138054050394197832),(14,178319815092505533),(15,115045041995164860),(16,92036033596131888),(17,23009008399032972),(18,5752252099758243),(20,46018016798065944),(24,4)]
private def b0wq : List (ℤ × Form) := [(732300946775909752,TerminalTransportLogRowTableJoint6412.r0.form),(43999130332778328,TerminalTransportLogRowTableJoint6412.r1.form),(115422409804509616,TerminalTransportLogRowTableJoint6412.r2.form),(92039292125847632,TerminalTransportLogRowTableJoint6412.r3.form),(-506198184778725384,TerminalTransportLogRowTableJoint6412.r5.form),(69027025197098916,TerminalTransportLogRowTableJoint6412.r8.form),(115045041995164860,TerminalTransportLogRowTableJoint6412.r10.form),(46018016798065944,TerminalTransportLogRowTableJoint6412.r11.form),(23009008399032972,TerminalTransportLogRowTableJoint6412.r12.form),(-138054050394197832,TerminalTransportLogRowTableJoint6412.r13.form),(178319815092505533,TerminalTransportLogRowTableJoint6412.r14.form),(115045041995164860,TerminalTransportLogRowTableJoint6412.r15.form),(92036033596131888,TerminalTransportLogRowTableJoint6412.r16.form),(23009008399032972,TerminalTransportLogRowTableJoint6412.r17.form),(5752252099758243,TerminalTransportLogRowTableJoint6412.r18.form),(46018016798065944,TerminalTransportLogRowTableJoint6412.r20.form),(4,TerminalTransportLogRowTableJoint6412.r24.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 21321643856808665784 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,732300946775909752),(1,43999130332778328),(2,115422409804509616),(3,92039292125847632),(5,-506198184778725384),(8,69027025197098916),(9,46018016798065944),(10,115045041995164860),(11,46018016798065944),(13,-138054050394197832),(14,178319815092505533),(15,115045041995164860),(16,92036033596131888),(17,23009008399032972),(18,5752252099758243),(21,23009008399032972),(24,4)]
private def b0wq : List (ℤ × Form) := [(732300946775909752,TerminalTransportLogRowTableJoint6412.r0.form),(43999130332778328,TerminalTransportLogRowTableJoint6412.r1.form),(115422409804509616,TerminalTransportLogRowTableJoint6412.r2.form),(92039292125847632,TerminalTransportLogRowTableJoint6412.r3.form),(-506198184778725384,TerminalTransportLogRowTableJoint6412.r5.form),(69027025197098916,TerminalTransportLogRowTableJoint6412.r8.form),(46018016798065944,TerminalTransportLogRowTableJoint6412.r9.form),(115045041995164860,TerminalTransportLogRowTableJoint6412.r10.form),(46018016798065944,TerminalTransportLogRowTableJoint6412.r11.form),(-138054050394197832,TerminalTransportLogRowTableJoint6412.r13.form),(178319815092505533,TerminalTransportLogRowTableJoint6412.r14.form),(115045041995164860,TerminalTransportLogRowTableJoint6412.r15.form),(92036033596131888,TerminalTransportLogRowTableJoint6412.r16.form),(23009008399032972,TerminalTransportLogRowTableJoint6412.r17.form),(5752252099758243,TerminalTransportLogRowTableJoint6412.r18.form),(23009008399032972,TerminalTransportLogRowTableJoint6412.r21.form),(4,TerminalTransportLogRowTableJoint6412.r24.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 21321643856808665784 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7


namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,634823253625863132),(3,506216106453641984),(5,-2784090014971129656),(8,379648638405154044),(10,632747730675256740),(11,253099092270102696),(12,126549546135051348),(13,-759297276810308088),(14,980758982546647947),(15,632747730675256740),(16,506198184540205392),(17,126549546135051348),(18,31637386533762837),(20,253099092270102696),(26,11)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,TerminalTransportLogRowTableJoint6412.r0.form),(241995216716271430,TerminalTransportLogRowTableJoint6412.r1.form),(634823253625863132,TerminalTransportLogRowTableJoint6412.r2.form),(506216106453641984,TerminalTransportLogRowTableJoint6412.r3.form),(-2784090014971129656,TerminalTransportLogRowTableJoint6412.r5.form),(379648638405154044,TerminalTransportLogRowTableJoint6412.r8.form),(632747730675256740,TerminalTransportLogRowTableJoint6412.r10.form),(253099092270102696,TerminalTransportLogRowTableJoint6412.r11.form),(126549546135051348,TerminalTransportLogRowTableJoint6412.r12.form),(-759297276810308088,TerminalTransportLogRowTableJoint6412.r13.form),(980758982546647947,TerminalTransportLogRowTableJoint6412.r14.form),(632747730675256740,TerminalTransportLogRowTableJoint6412.r15.form),(506198184540205392,TerminalTransportLogRowTableJoint6412.r16.form),(126549546135051348,TerminalTransportLogRowTableJoint6412.r17.form),(31637386533762837,TerminalTransportLogRowTableJoint6412.r18.form),(253099092270102696,TerminalTransportLogRowTableJoint6412.r20.form),(11,TerminalTransportLogRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 117269041148977244454 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,4027655205369705750),(1,241995216716271430),(2,634823253625863132),(3,506216106453641984),(5,-2784090014971129656),(8,379648638405154044),(9,253099092270102696),(10,632747730675256740),(11,253099092270102696),(13,-759297276810308088),(14,980758982546647947),(15,632747730675256740),(16,506198184540205392),(17,126549546135051348),(18,31637386533762837),(21,126549546135051348),(26,11)]
private def b0wq : List (ℤ × Form) := [(4027655205369705750,TerminalTransportLogRowTableJoint6412.r0.form),(241995216716271430,TerminalTransportLogRowTableJoint6412.r1.form),(634823253625863132,TerminalTransportLogRowTableJoint6412.r2.form),(506216106453641984,TerminalTransportLogRowTableJoint6412.r3.form),(-2784090014971129656,TerminalTransportLogRowTableJoint6412.r5.form),(379648638405154044,TerminalTransportLogRowTableJoint6412.r8.form),(253099092270102696,TerminalTransportLogRowTableJoint6412.r9.form),(632747730675256740,TerminalTransportLogRowTableJoint6412.r10.form),(253099092270102696,TerminalTransportLogRowTableJoint6412.r11.form),(-759297276810308088,TerminalTransportLogRowTableJoint6412.r13.form),(980758982546647947,TerminalTransportLogRowTableJoint6412.r14.form),(632747730675256740,TerminalTransportLogRowTableJoint6412.r15.form),(506198184540205392,TerminalTransportLogRowTableJoint6412.r16.form),(126549546135051348,TerminalTransportLogRowTableJoint6412.r17.form),(31637386533762837,TerminalTransportLogRowTableJoint6412.r18.form),(126549546135051348,TerminalTransportLogRowTableJoint6412.r21.form),(11,TerminalTransportLogRowTableJoint6412.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 117269041148977244454 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
end terminalTransportLogJoint6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLog

-- merged module BetaKernelTerminalTransportLogRows
section Merged_BetaKernelTerminalTransportLogRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLogJoint6412
open TerminalTransportLogRowTableJoint6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (((x 10) / (2 : ℚ)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10)))) + (x 7) + ((7 : ℚ) * (x 6)) + ((-7 : ℚ) * (x 5)) + ((-7 : ℚ) * (x 4))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((124404419 : ℚ) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((129647294 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(472 : ℚ)) * (x 4)) + ((-(472 : ℚ)) * (x 5)) + ((6360 : ℚ) * (x 6)) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(698165851770936313454724 : ℚ)) + ((126549558239940942 : ℚ) * (x 2)) + ((344137850645823496 : ℚ) * (x 4)) + ((172062380156618848 : ℚ) * (x 5)) + ((-(132226848912370408 : ℚ)) * (x 6)) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(698160439783144723142382 : ℚ)) + ((126549546194681346 : ℚ) * (x 2)) + ((344138295487208242 : ℚ) * (x 4)) + ((172062841376425386 : ℚ) * (x 5)) + ((-(132207456342103400 : ℚ)) * (x 6)) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1396331702883928609971498 : ℚ)) + ((253099116360621888 : ℚ) * (x 2)) + ((688275700967334462 : ℚ) * (x 4)) + ((344124760151087758 : ℚ) * (x 5)) + ((-(264453697700131708 : ℚ)) * (x 6)) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1396320878908345429346814 : ℚ)) + ((253099092270102696 : ℚ) * (x 2)) + ((688276590650103954 : ℚ) * (x 4)) + ((344125682590700834 : ℚ) * (x 5)) + ((-(264414912559597692 : ℚ)) * (x 6)) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLogJoint6412.Holds x 26 := by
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x
def SecondPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1) (rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k) (source : NativeRows x)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  have r0 := source.row0
  unfold Predicate0 at r0
  have r1 := source.row1
  unfold Predicate1 at r1
  have r2 := source.row2
  unfold Predicate2 at r2
  have r3 := source.row3
  unfold Predicate3 at r3
  have r5 := source.row5
  unfold Predicate5 at r5
  have r8 := source.row8
  unfold Predicate8 at r8
  have r10 := source.row10
  unfold Predicate10 at r10
  have r11 := source.row11
  unfold Predicate11 at r11
  have r12 := source.row12
  unfold Predicate12 at r12
  have r13 := source.row13
  unfold Predicate13 at r13
  have r14 := source.row14
  unfold Predicate14 at r14
  have r15 := source.row15
  unfold Predicate15 at r15
  have r16 := source.row16
  unfold Predicate16 at r16
  have r17 := source.row17
  unfold Predicate17 at r17
  have r18 := source.row18
  unfold Predicate18 at r18
  unfold Predicate20 at h
  unfold Predicate23 at p
  rcases rounded 2 5516936 (by decide) with h0|h0
  · rcases rounded 5 0 (by decide) with h1|h1
    · norm_num at h0 h1
      linarith only [r2, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0, h1]
    · rcases rounded 2 5516934 (by decide) with h2|h2
      · norm_num at h0 h1 h2
        linarith only [r0, r2, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h2]
      · rcases rounded 6 0 (by decide) with h3|h3
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, p, h1, h2, h3]
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0, h3]
  · norm_num at h0
    linarith only [r0, r1, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0]

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1) (rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k) (source : NativeRows x)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  have r0 := source.row0
  unfold Predicate0 at r0
  have r1 := source.row1
  unfold Predicate1 at r1
  have r2 := source.row2
  unfold Predicate2 at r2
  have r3 := source.row3
  unfold Predicate3 at r3
  have r5 := source.row5
  unfold Predicate5 at r5
  have r8 := source.row8
  unfold Predicate8 at r8
  have r9 := source.row9
  unfold Predicate9 at r9
  have r10 := source.row10
  unfold Predicate10 at r10
  have r11 := source.row11
  unfold Predicate11 at r11
  have r13 := source.row13
  unfold Predicate13 at r13
  have r14 := source.row14
  unfold Predicate14 at r14
  have r15 := source.row15
  unfold Predicate15 at r15
  have r16 := source.row16
  unfold Predicate16 at r16
  have r17 := source.row17
  unfold Predicate17 at r17
  have r18 := source.row18
  unfold Predicate18 at r18
  unfold Predicate21 at h
  unfold Predicate23 at p
  rcases rounded 2 5516936 (by decide) with h0|h0
  · rcases rounded 5 0 (by decide) with h1|h1
    · norm_num at h0 h1
      linarith only [r2, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0, h1]
    · rcases rounded 2 5516934 (by decide) with h2|h2
      · norm_num at h0 h1 h2
        linarith only [r0, r2, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h2]
      · rcases rounded 6 0 (by decide) with h3|h3
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, p, h1, h2, h3]
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0, h3]
  · norm_num at h0
    linarith only [r0, r1, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0]

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1) (rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k) (source : NativeRows x)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  have r0 := source.row0
  unfold Predicate0 at r0
  have r1 := source.row1
  unfold Predicate1 at r1
  have r2 := source.row2
  unfold Predicate2 at r2
  have r3 := source.row3
  unfold Predicate3 at r3
  have r5 := source.row5
  unfold Predicate5 at r5
  have r8 := source.row8
  unfold Predicate8 at r8
  have r10 := source.row10
  unfold Predicate10 at r10
  have r11 := source.row11
  unfold Predicate11 at r11
  have r12 := source.row12
  unfold Predicate12 at r12
  have r13 := source.row13
  unfold Predicate13 at r13
  have r14 := source.row14
  unfold Predicate14 at r14
  have r15 := source.row15
  unfold Predicate15 at r15
  have r16 := source.row16
  unfold Predicate16 at r16
  have r17 := source.row17
  unfold Predicate17 at r17
  have r18 := source.row18
  unfold Predicate18 at r18
  unfold Predicate20 at h
  unfold Predicate25 at p
  rcases rounded 2 5516936 (by decide) with h0|h0
  · rcases rounded 5 0 (by decide) with h1|h1
    · norm_num at h0 h1
      linarith only [r2, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0, h1]
    · rcases rounded 2 5516934 (by decide) with h2|h2
      · norm_num at h0 h1 h2
        linarith only [r0, r2, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h2]
      · rcases rounded 6 0 (by decide) with h3|h3
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, p, h1, h2, h3]
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0, h3]
  · norm_num at h0
    linarith only [r0, r1, r3, r5, r8, r10, r11, r12, r13, r14, r15, r16, r17, r18, h, p, h0]

private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1) (rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k) (source : NativeRows x)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  have r0 := source.row0
  unfold Predicate0 at r0
  have r1 := source.row1
  unfold Predicate1 at r1
  have r2 := source.row2
  unfold Predicate2 at r2
  have r3 := source.row3
  unfold Predicate3 at r3
  have r5 := source.row5
  unfold Predicate5 at r5
  have r8 := source.row8
  unfold Predicate8 at r8
  have r9 := source.row9
  unfold Predicate9 at r9
  have r10 := source.row10
  unfold Predicate10 at r10
  have r11 := source.row11
  unfold Predicate11 at r11
  have r13 := source.row13
  unfold Predicate13 at r13
  have r14 := source.row14
  unfold Predicate14 at r14
  have r15 := source.row15
  unfold Predicate15 at r15
  have r16 := source.row16
  unfold Predicate16 at r16
  have r17 := source.row17
  unfold Predicate17 at r17
  have r18 := source.row18
  unfold Predicate18 at r18
  unfold Predicate21 at h
  unfold Predicate25 at p
  rcases rounded 2 5516936 (by decide) with h0|h0
  · rcases rounded 5 0 (by decide) with h1|h1
    · norm_num at h0 h1
      linarith only [r2, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0, h1]
    · rcases rounded 2 5516934 (by decide) with h2|h2
      · norm_num at h0 h1 h2
        linarith only [r0, r2, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h2]
      · rcases rounded 6 0 (by decide) with h3|h3
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, p, h1, h2, h3]
        · norm_num at h0 h1 h2 h3
          linarith only [r0, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0, h3]
  · norm_num at h0
    linarith only [r0, r1, r3, r5, r8, r9, r10, r11, r13, r14, r15, r16, r17, r18, h, p, h0]

private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLogJoint6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLogJoint6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (rounded : ∀ k : ℕ, ∀ n : ℤ, (k=2 ∨ k=5 ∨ k=6) → x k≤(n:ℚ) ∨ ((n+1:ℤ):ℚ)≤x k) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportLogJoint6412.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportLogJoint6412.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h
  · exact exclude_case0 x hx rows p h
  · exact exclude_case1 x hx rows p h
  · exact exclude_case2 x hx rows p h
  · exact exclude_case3 x hx rows p h
  · exact exclude_case4 x hx rounded source rows p h
  · exact exclude_case5 x hx rounded source rows p h
  · exact exclude_case6 x hx rows p h
  · exact exclude_case7 x hx rows p h
  · exact exclude_case8 x hx rounded source rows p h
  · exact exclude_case9 x hx rounded source rows p h
  · exact exclude_case10 x hx rows p h
  · exact exclude_case11 x hx rows p h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLogJoint6412

end Merged_BetaKernelTerminalTransportLogRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLogJoint6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  classical
  by_contra no
  simp only [PriceFailure,not_or] at no
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := no
  unfold Predicate19 at h₁
  unfold Predicate22 at h₂
  unfold Predicate23 at h₃
  unfold Predicate24 at h₄
  unfold Predicate25 at h₅
  unfold Predicate26 at h₆
  rw [ha,hb,hc,he] at h₁
  rw [hw,ha,hb,hc,he] at h₂ h₃ h₄ h₅ h₆
  have lift_nonneg (z : ℤ) (h : (0:ℚ) ≤ z) : 0 ≤ z := by exact_mod_cast h
  apply unpaid
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₁]
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLogJoint6412
