import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLog
section Merged_BetaKernelTerminalTransportLog
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLogRowTable6412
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
def r19 : Row := ⟨(n 135452963 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n 0 (n (-510) z z) (n 9998 z z))), .lt⟩
def r20 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 z z)) (n 0 (n 0 (n 4 z z) z) (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 140695838 (n 0 (n 0 (n (-510) z z) z) (n (-510) z z)) (n (-1) (n (-510) z z) (n 9998 z z))), .lt⟩
def r23 : Row := ⟨(n (-894668905320728047120792) (n 0 (n 0 (n 423029410150 z z) z) (n 220483474221740296 z z)) (n 162167949260908088 (n 440982489967405162 z z) (n (-166971818988835070) z z))), .le⟩
def r24 : Row := ⟨(n (-894662139479549780448992) (n 0 (n 0 (n 1022409196480 z z) z) (n 220484054578246922 z z)) (n 162167935268978936 (n 440983051299254646 z z) (n (-166943122606248200) z z))), .le⟩
def r25 : Row := ⟨(n (-1789337809877180816991458) (n 0 (n 0 (n 846058820300 z z) z) (n 440966948255131288 z z)) (n 324335898383282224 (n 881964979558098078 z z) (n (-333943637835033766) z z))), .le⟩
def r26 : Row := ⟨(n (-1789324278194824283647858) (n 0 (n 0 (n 2044818392960 z z) z) (n 440968108968144540 z z)) (n 324335870399423920 (n 881966102221797046 z z) (n (-333886245069860026) z z))), .le⟩
end TerminalTransportLogRowTable6412
namespace terminalTransportLog6412
open TerminalTransportLogRowTable6412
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
private def b0w : Weights := [(2,385216),(4,12240),(6,-44880),(7,22440),(8,3060),(10,5100),(11,2040),(12,1020),(13,-6120),(14,7905),(15,5100),(16,4080),(17,1020),(18,255),(19,32),(20,2040)]
private def b0wq : List (ℤ × Form) := [(385216,TerminalTransportLogRowTable6412.r2.form),(12240,TerminalTransportLogRowTable6412.r4.form),(-44880,TerminalTransportLogRowTable6412.r6.form),(22440,TerminalTransportLogRowTable6412.r7.form),(3060,TerminalTransportLogRowTable6412.r8.form),(5100,TerminalTransportLogRowTable6412.r10.form),(2040,TerminalTransportLogRowTable6412.r11.form),(1020,TerminalTransportLogRowTable6412.r12.form),(-6120,TerminalTransportLogRowTable6412.r13.form),(7905,TerminalTransportLogRowTable6412.r14.form),(5100,TerminalTransportLogRowTable6412.r15.form),(4080,TerminalTransportLogRowTable6412.r16.form),(1020,TerminalTransportLogRowTable6412.r17.form),(255,TerminalTransportLogRowTable6412.r18.form),(32,TerminalTransportLogRowTable6412.r19.form),(2040,TerminalTransportLogRowTable6412.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 174231016 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,385216),(4,12240),(6,-44880),(7,22440),(8,3060),(9,2040),(10,5100),(11,2040),(13,-6120),(14,7905),(15,5100),(16,4080),(17,1020),(18,255),(19,32),(21,1020)]
private def b0wq : List (ℤ × Form) := [(385216,TerminalTransportLogRowTable6412.r2.form),(12240,TerminalTransportLogRowTable6412.r4.form),(-44880,TerminalTransportLogRowTable6412.r6.form),(22440,TerminalTransportLogRowTable6412.r7.form),(3060,TerminalTransportLogRowTable6412.r8.form),(2040,TerminalTransportLogRowTable6412.r9.form),(5100,TerminalTransportLogRowTable6412.r10.form),(2040,TerminalTransportLogRowTable6412.r11.form),(-6120,TerminalTransportLogRowTable6412.r13.form),(7905,TerminalTransportLogRowTable6412.r14.form),(5100,TerminalTransportLogRowTable6412.r15.form),(4080,TerminalTransportLogRowTable6412.r16.form),(1020,TerminalTransportLogRowTable6412.r17.form),(255,TerminalTransportLogRowTable6412.r18.form),(32,TerminalTransportLogRowTable6412.r19.form),(1020,TerminalTransportLogRowTable6412.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 174231016 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,192576),(4,6128),(5,16),(6,-22384),(7,11192),(8,1524),(10,2540),(11,1016),(12,508),(13,-3048),(14,3937),(15,2540),(16,2032),(17,508),(18,127),(20,1016),(22,16)]
private def b0wq : List (ℤ × Form) := [(192576,TerminalTransportLogRowTable6412.r2.form),(6128,TerminalTransportLogRowTable6412.r4.form),(16,TerminalTransportLogRowTable6412.r5.form),(-22384,TerminalTransportLogRowTable6412.r6.form),(11192,TerminalTransportLogRowTable6412.r7.form),(1524,TerminalTransportLogRowTable6412.r8.form),(2540,TerminalTransportLogRowTable6412.r10.form),(1016,TerminalTransportLogRowTable6412.r11.form),(508,TerminalTransportLogRowTable6412.r12.form),(-3048,TerminalTransportLogRowTable6412.r13.form),(3937,TerminalTransportLogRowTable6412.r14.form),(2540,TerminalTransportLogRowTable6412.r15.form),(2032,TerminalTransportLogRowTable6412.r16.form),(508,TerminalTransportLogRowTable6412.r17.form),(127,TerminalTransportLogRowTable6412.r18.form),(1016,TerminalTransportLogRowTable6412.r20.form),(16,TerminalTransportLogRowTable6412.r22.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 86808664 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,192576),(4,6128),(5,16),(6,-22384),(7,11192),(8,1524),(9,1016),(10,2540),(11,1016),(13,-3048),(14,3937),(15,2540),(16,2032),(17,508),(18,127),(21,508),(22,16)]
private def b0wq : List (ℤ × Form) := [(192576,TerminalTransportLogRowTable6412.r2.form),(6128,TerminalTransportLogRowTable6412.r4.form),(16,TerminalTransportLogRowTable6412.r5.form),(-22384,TerminalTransportLogRowTable6412.r6.form),(11192,TerminalTransportLogRowTable6412.r7.form),(1524,TerminalTransportLogRowTable6412.r8.form),(1016,TerminalTransportLogRowTable6412.r9.form),(2540,TerminalTransportLogRowTable6412.r10.form),(1016,TerminalTransportLogRowTable6412.r11.form),(-3048,TerminalTransportLogRowTable6412.r13.form),(3937,TerminalTransportLogRowTable6412.r14.form),(2540,TerminalTransportLogRowTable6412.r15.form),(2032,TerminalTransportLogRowTable6412.r16.form),(508,TerminalTransportLogRowTable6412.r17.form),(127,TerminalTransportLogRowTable6412.r18.form),(508,TerminalTransportLogRowTable6412.r21.form),(16,TerminalTransportLogRowTable6412.r22.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 86808664 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,433661280775527462),(3,324340551845327826),(5,-1783847441869988968),(8,243251923891362132),(10,405419873152270220),(11,162167949260908088),(12,81083974630454044),(13,-486503847782724264),(14,628400803386018841),(15,405419873152270220),(16,324335898521816176),(17,81083974630454044),(18,20270993657613511),(20,162167949260908088),(23,11)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,TerminalTransportLogRowTable6412.r0.form),(154966926786430024,TerminalTransportLogRowTable6412.r1.form),(433661280775527462,TerminalTransportLogRowTable6412.r2.form),(324340551845327826,TerminalTransportLogRowTable6412.r3.form),(-1783847441869988968,TerminalTransportLogRowTable6412.r5.form),(243251923891362132,TerminalTransportLogRowTable6412.r8.form),(405419873152270220,TerminalTransportLogRowTable6412.r10.form),(162167949260908088,TerminalTransportLogRowTable6412.r11.form),(81083974630454044,TerminalTransportLogRowTable6412.r12.form),(-486503847782724264,TerminalTransportLogRowTable6412.r13.form),(628400803386018841,TerminalTransportLogRowTable6412.r14.form),(405419873152270220,TerminalTransportLogRowTable6412.r15.form),(324335898521816176,TerminalTransportLogRowTable6412.r16.form),(81083974630454044,TerminalTransportLogRowTable6412.r17.form),(20270993657613511,TerminalTransportLogRowTable6412.r18.form),(162167949260908088,TerminalTransportLogRowTable6412.r20.form),(11,TerminalTransportLogRowTable6412.r23.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 14536368339460649512 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,2580456099988743550),(1,154966926786430024),(2,433661280775527462),(3,324340551845327826),(5,-1783847441869988968),(8,243251923891362132),(9,162167949260908088),(10,405419873152270220),(11,162167949260908088),(13,-486503847782724264),(14,628400803386018841),(15,405419873152270220),(16,324335898521816176),(17,81083974630454044),(18,20270993657613511),(21,81083974630454044),(23,11)]
private def b0wq : List (ℤ × Form) := [(2580456099988743550,TerminalTransportLogRowTable6412.r0.form),(154966926786430024,TerminalTransportLogRowTable6412.r1.form),(433661280775527462,TerminalTransportLogRowTable6412.r2.form),(324340551845327826,TerminalTransportLogRowTable6412.r3.form),(-1783847441869988968,TerminalTransportLogRowTable6412.r5.form),(243251923891362132,TerminalTransportLogRowTable6412.r8.form),(162167949260908088,TerminalTransportLogRowTable6412.r9.form),(405419873152270220,TerminalTransportLogRowTable6412.r10.form),(162167949260908088,TerminalTransportLogRowTable6412.r11.form),(-486503847782724264,TerminalTransportLogRowTable6412.r13.form),(628400803386018841,TerminalTransportLogRowTable6412.r14.form),(405419873152270220,TerminalTransportLogRowTable6412.r15.form),(324335898521816176,TerminalTransportLogRowTable6412.r16.form),(81083974630454044,TerminalTransportLogRowTable6412.r17.form),(20270993657613511,TerminalTransportLogRowTable6412.r18.form),(81083974630454044,TerminalTransportLogRowTable6412.r21.form),(11,TerminalTransportLogRowTable6412.r23.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 14536368339460649512 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,39452431372452264),(3,29486101549010832),(5,-162167935268978936),(8,22113809354860764),(10,36856348924767940),(11,14742539569907176),(12,7371269784953588),(13,-44227618709721528),(14,57127340833390307),(15,36856348924767940),(16,29485079139814352),(17,7371269784953588),(18,1842817446238397),(20,14742539569907176),(24,1)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,TerminalTransportLogRowTable6412.r0.form),(14088500599546458,TerminalTransportLogRowTable6412.r1.form),(39452431372452264,TerminalTransportLogRowTable6412.r2.form),(29486101549010832,TerminalTransportLogRowTable6412.r3.form),(-162167935268978936,TerminalTransportLogRowTable6412.r5.form),(22113809354860764,TerminalTransportLogRowTable6412.r8.form),(36856348924767940,TerminalTransportLogRowTable6412.r10.form),(14742539569907176,TerminalTransportLogRowTable6412.r11.form),(7371269784953588,TerminalTransportLogRowTable6412.r12.form),(-44227618709721528,TerminalTransportLogRowTable6412.r13.form),(57127340833390307,TerminalTransportLogRowTable6412.r14.form),(36856348924767940,TerminalTransportLogRowTable6412.r15.form),(29485079139814352,TerminalTransportLogRowTable6412.r16.form),(7371269784953588,TerminalTransportLogRowTable6412.r17.form),(1842817446238397,TerminalTransportLogRowTable6412.r18.form),(14742539569907176,TerminalTransportLogRowTable6412.r20.form),(1,TerminalTransportLogRowTable6412.r24.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 8010136628934625456 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,234587497320554182),(1,14088500599546458),(2,39452431372452264),(3,29486101549010832),(5,-162167935268978936),(8,22113809354860764),(9,14742539569907176),(10,36856348924767940),(11,14742539569907176),(13,-44227618709721528),(14,57127340833390307),(15,36856348924767940),(16,29485079139814352),(17,7371269784953588),(18,1842817446238397),(21,7371269784953588),(24,1)]
private def b0wq : List (ℤ × Form) := [(234587497320554182,TerminalTransportLogRowTable6412.r0.form),(14088500599546458,TerminalTransportLogRowTable6412.r1.form),(39452431372452264,TerminalTransportLogRowTable6412.r2.form),(29486101549010832,TerminalTransportLogRowTable6412.r3.form),(-162167935268978936,TerminalTransportLogRowTable6412.r5.form),(22113809354860764,TerminalTransportLogRowTable6412.r8.form),(14742539569907176,TerminalTransportLogRowTable6412.r9.form),(36856348924767940,TerminalTransportLogRowTable6412.r10.form),(14742539569907176,TerminalTransportLogRowTable6412.r11.form),(-44227618709721528,TerminalTransportLogRowTable6412.r13.form),(57127340833390307,TerminalTransportLogRowTable6412.r14.form),(36856348924767940,TerminalTransportLogRowTable6412.r15.form),(29485079139814352,TerminalTransportLogRowTable6412.r16.form),(7371269784953588,TerminalTransportLogRowTable6412.r17.form),(1842817446238397,TerminalTransportLogRowTable6412.r18.form),(7371269784953588,TerminalTransportLogRowTable6412.r21.form),(1,TerminalTransportLogRowTable6412.r24.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 8010136628934625456 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,867322561180579710),(3,648681103413587748),(5,-3567694882216104464),(8,486503847574923336),(10,810839745958205560),(11,324335898383282224),(12,162167949191641112),(13,-973007695149846672),(14,1256801606235218618),(15,810839745958205560),(16,648671796766564448),(17,162167949191641112),(18,40541987297910278),(20,324335898383282224),(25,11)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,TerminalTransportLogRowTable6412.r0.form),(309933853440493032,TerminalTransportLogRowTable6412.r1.form),(867322561180579710,TerminalTransportLogRowTable6412.r2.form),(648681103413587748,TerminalTransportLogRowTable6412.r3.form),(-3567694882216104464,TerminalTransportLogRowTable6412.r5.form),(486503847574923336,TerminalTransportLogRowTable6412.r8.form),(810839745958205560,TerminalTransportLogRowTable6412.r10.form),(324335898383282224,TerminalTransportLogRowTable6412.r11.form),(162167949191641112,TerminalTransportLogRowTable6412.r12.form),(-973007695149846672,TerminalTransportLogRowTable6412.r13.form),(1256801606235218618,TerminalTransportLogRowTable6412.r14.form),(810839745958205560,TerminalTransportLogRowTable6412.r15.form),(648671796766564448,TerminalTransportLogRowTable6412.r16.form),(162167949191641112,TerminalTransportLogRowTable6412.r17.form),(40541987297910278,TerminalTransportLogRowTable6412.r18.form),(324335898383282224,TerminalTransportLogRowTable6412.r20.form),(11,TerminalTransportLogRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 29072736594276860714 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,5160912197773127722),(1,309933853440493032),(2,867322561180579710),(3,648681103413587748),(5,-3567694882216104464),(8,486503847574923336),(9,324335898383282224),(10,810839745958205560),(11,324335898383282224),(13,-973007695149846672),(14,1256801606235218618),(15,810839745958205560),(16,648671796766564448),(17,162167949191641112),(18,40541987297910278),(21,162167949191641112),(25,11)]
private def b0wq : List (ℤ × Form) := [(5160912197773127722,TerminalTransportLogRowTable6412.r0.form),(309933853440493032,TerminalTransportLogRowTable6412.r1.form),(867322561180579710,TerminalTransportLogRowTable6412.r2.form),(648681103413587748,TerminalTransportLogRowTable6412.r3.form),(-3567694882216104464,TerminalTransportLogRowTable6412.r5.form),(486503847574923336,TerminalTransportLogRowTable6412.r8.form),(324335898383282224,TerminalTransportLogRowTable6412.r9.form),(810839745958205560,TerminalTransportLogRowTable6412.r10.form),(324335898383282224,TerminalTransportLogRowTable6412.r11.form),(-973007695149846672,TerminalTransportLogRowTable6412.r13.form),(1256801606235218618,TerminalTransportLogRowTable6412.r14.form),(810839745958205560,TerminalTransportLogRowTable6412.r15.form),(648671796766564448,TerminalTransportLogRowTable6412.r16.form),(162167949191641112,TerminalTransportLogRowTable6412.r17.form),(40541987297910278,TerminalTransportLogRowTable6412.r18.form),(162167949191641112,TerminalTransportLogRowTable6412.r21.form),(11,TerminalTransportLogRowTable6412.r25.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 29072736594276860714 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,867953489823474594),(3,648694233801170400),(5,-3567694574393663120),(8,486503805599135880),(10,810839675998559800),(11,324335870399423920),(12,162167935199711960),(13,-973007611198271760),(14,1256801497797767690),(15,810839675998559800),(16,648671740798847840),(17,162167935199711960),(18,40541983799927990),(20,324335870399423920),(26,11)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,TerminalTransportLogRowTable6412.r0.form),(309947013057655060,TerminalTransportLogRowTable6412.r1.form),(867953489823474594,TerminalTransportLogRowTable6412.r2.form),(648694233801170400,TerminalTransportLogRowTable6412.r3.form),(-3567694574393663120,TerminalTransportLogRowTable6412.r5.form),(486503805599135880,TerminalTransportLogRowTable6412.r8.form),(810839675998559800,TerminalTransportLogRowTable6412.r10.form),(324335870399423920,TerminalTransportLogRowTable6412.r11.form),(162167935199711960,TerminalTransportLogRowTable6412.r12.form),(-973007611198271760,TerminalTransportLogRowTable6412.r13.form),(1256801497797767690,TerminalTransportLogRowTable6412.r14.form),(810839675998559800,TerminalTransportLogRowTable6412.r15.form),(648671740798847840,TerminalTransportLogRowTable6412.r16.form),(162167935199711960,TerminalTransportLogRowTable6412.r17.form),(40541983799927990,TerminalTransportLogRowTable6412.r18.form),(324335870399423920,TerminalTransportLogRowTable6412.r20.form),(11,TerminalTransportLogRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 176223005751917321722 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,5160924938847832626),(1,309947013057655060),(2,867953489823474594),(3,648694233801170400),(5,-3567694574393663120),(8,486503805599135880),(9,324335870399423920),(10,810839675998559800),(11,324335870399423920),(13,-973007611198271760),(14,1256801497797767690),(15,810839675998559800),(16,648671740798847840),(17,162167935199711960),(18,40541983799927990),(21,162167935199711960),(26,11)]
private def b0wq : List (ℤ × Form) := [(5160924938847832626,TerminalTransportLogRowTable6412.r0.form),(309947013057655060,TerminalTransportLogRowTable6412.r1.form),(867953489823474594,TerminalTransportLogRowTable6412.r2.form),(648694233801170400,TerminalTransportLogRowTable6412.r3.form),(-3567694574393663120,TerminalTransportLogRowTable6412.r5.form),(486503805599135880,TerminalTransportLogRowTable6412.r8.form),(324335870399423920,TerminalTransportLogRowTable6412.r9.form),(810839675998559800,TerminalTransportLogRowTable6412.r10.form),(324335870399423920,TerminalTransportLogRowTable6412.r11.form),(-973007611198271760,TerminalTransportLogRowTable6412.r13.form),(1256801497797767690,TerminalTransportLogRowTable6412.r14.form),(810839675998559800,TerminalTransportLogRowTable6412.r15.form),(648671740798847840,TerminalTransportLogRowTable6412.r16.form),(162167935199711960,TerminalTransportLogRowTable6412.r17.form),(40541983799927990,TerminalTransportLogRowTable6412.r18.form),(162167935199711960,TerminalTransportLogRowTable6412.r21.form),(11,TerminalTransportLogRowTable6412.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 176223005751917321722 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
end terminalTransportLog6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLog

-- merged module BetaKernelTerminalTransportLogRows
section Merged_BetaKernelTerminalTransportLogRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog6412
open TerminalTransportLogRowTable6412
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLog6412.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLog6412.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLog6412.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLog6412.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (47821 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLog6412.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLog6412.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLog6412.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433373 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLog6412.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLog6412.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLog6412.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLog6412.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLog6412.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLog6412.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLog6412.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLog6412.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLog6412.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLog6412.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLog6412.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (((x 10) / (2 : ℚ)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10)))) + (x 7) + ((7 : ℚ) * (x 6)) + ((-7 : ℚ) * (x 5)) + ((-7 : ℚ) * (x 4))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLog6412.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((135452963 : ℚ) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLog6412.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLog6412.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLog6412.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((140695838 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLog6412.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(894668905320728047120792 : ℚ)) + ((162167949260908088 : ℚ) * (x 2)) + ((440982489967405162 : ℚ) * (x 4)) + ((220483474221740296 : ℚ) * (x 5)) + ((-(166971818988835070 : ℚ)) * (x 6)) + ((423029410150 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLog6412.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(894662139479549780448992 : ℚ)) + ((162167935268978936 : ℚ) * (x 2)) + ((440983051299254646 : ℚ) * (x 4)) + ((220484054578246922 : ℚ) * (x 5)) + ((-(166943122606248200 : ℚ)) * (x 6)) + ((1022409196480 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLog6412.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1789337809877180816991458 : ℚ)) + ((324335898383282224 : ℚ) * (x 2)) + ((881964979558098078 : ℚ) * (x 4)) + ((440966948255131288 : ℚ) * (x 5)) + ((-(333943637835033766 : ℚ)) * (x 6)) + ((846058820300 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLog6412.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1789324278194824283647858 : ℚ)) + ((324335870399423920 : ℚ) * (x 2)) + ((881966102221797046 : ℚ) * (x 4)) + ((440968108968144540 : ℚ) * (x 5)) + ((-(333886245069860026 : ℚ)) * (x 6)) + ((2044818392960 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLog6412.Holds x 26 := by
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
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog6412.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog6412.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportLog6412.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportLog6412.Holds x i.val by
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
  · exact exclude_case4 x hx rows p h
  · exact exclude_case5 x hx rows p h
  · exact exclude_case6 x hx rows p h
  · exact exclude_case7 x hx rows p h
  · exact exclude_case8 x hx rows p h
  · exact exclude_case9 x hx rows p h
  · exact exclude_case10 x hx rows p h
  · exact exclude_case11 x hx rows p h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog6412

end Merged_BetaKernelTerminalTransportLogRows

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog6412
theorem price_failure_extended {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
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
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog6412
