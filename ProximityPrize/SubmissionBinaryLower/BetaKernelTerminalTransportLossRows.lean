import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLoss
section Merged_BetaKernelTerminalTransportLoss
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLossRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n (-36773) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433613) (n 1 (n 2 z z) z) z), .lt⟩
def r7 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r11 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r12 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r14 : Row := ⟨(n 1 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n (-1) (n 2 z z) z) z)) (n 0 (n 0 (n (-1) z z) z) z)), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) (n 1 z z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n (-2) z z)))), .eq⟩
def r16 : Row := ⟨(n 24 (n (-9) (n 0 (n 0 (n 1 z z) z) z) z) (n 0 (n 0 (n 1 z z) z) (n 0 (n 4 (n (-2) z z) z) (n 4 z z)))), .le⟩
def r17 : Row := ⟨(n 58720256 (n 0 (n 0 (n (-8) (n (-7) z z) z) (n (-56) (n (-34) z z) z)) (n (-232) (n 0 (n (-48) z z) z) (n 56 z z))) (n 0 (n (-336) z z) (n 336 (n (-56) z z) z))), .le⟩
def r18 : Row := ⟨(n 212745599 (n 0 (n 0 (n (-300) z z) z) (n (-300) z z)) (n 0 (n (-300) z z) (n 4950 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 217988474 (n 0 (n 0 (n (-300) z z) z) (n (-300) z z)) (n (-1) (n (-300) z z) (n 4950 z z))), .lt⟩
def r22 : Row := ⟨(n (-155128375441733959476442) (n 0 (n 0 (n 59923192550 z z) z) (n 38457174297465046 z z)) (n 28133382578145948 (n 76919686781755546 z z) (n (-26752814990892446) z z))), .le⟩
def r23 : Row := ⟨(n (-155128134432460375120802) (n 0 (n 0 (n 83589924800 z z) z) (n 38457196468629726 z z)) (n 28133381484056378 (n 76919707457142726 z z) (n (-26751694171285056) z z))), .le⟩
def r24 : Row := ⟨(n (-310256750711102013688630) (n 0 (n 0 (n 119846385100 z z) z) (n 76914348552199590 z z)) (n 56266765125032194 (n 153839373478044090 z z) (n (-53505629952059388) z z))), .le⟩
def r25 : Row := ⟨(n (-310256268692554844977350) (n 0 (n 0 (n 167179849600 z z) z) (n 76914392894528950 z z)) (n 56266762936853054 (n 153839414828818450 z z) (n (-53503388312844608) z z))), .le⟩
def r26 : Row := ⟨(n 8388608 (n 0 (n 0 (n 2 (n (-1) z z) z) (n (-8) (n (-5) z z) z)) (n (-32) (n 0 (n (-7) z z) z) (n 8 z z))) (n 0 (n (-40) z z) (n 54 (n (-8) z z) z))), .le⟩
end TerminalTransportLossRowTable
namespace terminalTransportLoss
open TerminalTransportLossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19,26].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,20,26].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [19,21,26].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [20,21,26].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [19,22,26].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [20,22,26].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [19,23,26].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [20,23,26].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [19,24,26].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [20,24,26].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [19,25,26].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [20,25,26].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,1200),(2,71550),(3,3000),(5,-9300),(6,4650),(7,675),(8,150),(9,375),(10,300),(11,375),(12,-1950),(13,750),(14,375),(15,1200),(16,225),(18,11),(19,750),(26,150)]
private def b0wq : List (ℤ × Form) := [(1200,TerminalTransportLossRowTable.r1.form),(71550,TerminalTransportLossRowTable.r2.form),(3000,TerminalTransportLossRowTable.r3.form),(-9300,TerminalTransportLossRowTable.r5.form),(4650,TerminalTransportLossRowTable.r6.form),(675,TerminalTransportLossRowTable.r7.form),(150,TerminalTransportLossRowTable.r8.form),(375,TerminalTransportLossRowTable.r9.form),(300,TerminalTransportLossRowTable.r10.form),(375,TerminalTransportLossRowTable.r11.form),(-1950,TerminalTransportLossRowTable.r12.form),(750,TerminalTransportLossRowTable.r13.form),(375,TerminalTransportLossRowTable.r14.form),(1200,TerminalTransportLossRowTable.r15.form),(225,TerminalTransportLossRowTable.r16.form),(11,TerminalTransportLossRowTable.r18.form),(750,TerminalTransportLossRowTable.r19.form),(150,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1471885489 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,1200),(2,71550),(3,3000),(5,-9300),(6,4650),(7,675),(8,150),(9,1125),(10,300),(12,-1950),(13,750),(14,375),(15,1200),(16,225),(18,11),(20,375),(26,150)]
private def b0wq : List (ℤ × Form) := [(1200,TerminalTransportLossRowTable.r1.form),(71550,TerminalTransportLossRowTable.r2.form),(3000,TerminalTransportLossRowTable.r3.form),(-9300,TerminalTransportLossRowTable.r5.form),(4650,TerminalTransportLossRowTable.r6.form),(675,TerminalTransportLossRowTable.r7.form),(150,TerminalTransportLossRowTable.r8.form),(1125,TerminalTransportLossRowTable.r9.form),(300,TerminalTransportLossRowTable.r10.form),(-1950,TerminalTransportLossRowTable.r12.form),(750,TerminalTransportLossRowTable.r13.form),(375,TerminalTransportLossRowTable.r14.form),(1200,TerminalTransportLossRowTable.r15.form),(225,TerminalTransportLossRowTable.r16.form),(11,TerminalTransportLossRowTable.r18.form),(375,TerminalTransportLossRowTable.r20.form),(150,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1471885489 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,2384),(2,143004),(3,6004),(4,22),(5,-18520),(6,9260),(7,1341),(8,298),(9,745),(10,596),(11,745),(12,-3874),(13,1490),(14,745),(15,2384),(16,447),(19,1490),(21,22),(26,298)]
private def b0wq : List (ℤ × Form) := [(2384,TerminalTransportLossRowTable.r1.form),(143004,TerminalTransportLossRowTable.r2.form),(6004,TerminalTransportLossRowTable.r3.form),(22,TerminalTransportLossRowTable.r4.form),(-18520,TerminalTransportLossRowTable.r5.form),(9260,TerminalTransportLossRowTable.r6.form),(1341,TerminalTransportLossRowTable.r7.form),(298,TerminalTransportLossRowTable.r8.form),(745,TerminalTransportLossRowTable.r9.form),(596,TerminalTransportLossRowTable.r10.form),(745,TerminalTransportLossRowTable.r11.form),(-3874,TerminalTransportLossRowTable.r12.form),(1490,TerminalTransportLossRowTable.r13.form),(745,TerminalTransportLossRowTable.r14.form),(2384,TerminalTransportLossRowTable.r15.form),(447,TerminalTransportLossRowTable.r16.form),(1490,TerminalTransportLossRowTable.r19.form),(22,TerminalTransportLossRowTable.r21.form),(298,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 2944191050 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,2384),(2,143004),(3,6004),(4,22),(5,-18520),(6,9260),(7,1341),(8,298),(9,2235),(10,596),(12,-3874),(13,1490),(14,745),(15,2384),(16,447),(20,745),(21,22),(26,298)]
private def b0wq : List (ℤ × Form) := [(2384,TerminalTransportLossRowTable.r1.form),(143004,TerminalTransportLossRowTable.r2.form),(6004,TerminalTransportLossRowTable.r3.form),(22,TerminalTransportLossRowTable.r4.form),(-18520,TerminalTransportLossRowTable.r5.form),(9260,TerminalTransportLossRowTable.r6.form),(1341,TerminalTransportLossRowTable.r7.form),(298,TerminalTransportLossRowTable.r8.form),(2235,TerminalTransportLossRowTable.r9.form),(596,TerminalTransportLossRowTable.r10.form),(-3874,TerminalTransportLossRowTable.r12.form),(1490,TerminalTransportLossRowTable.r13.form),(745,TerminalTransportLossRowTable.r14.form),(2384,TerminalTransportLossRowTable.r15.form),(447,TerminalTransportLossRowTable.r16.form),(745,TerminalTransportLossRowTable.r20.form),(22,TerminalTransportLossRowTable.r21.form),(298,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 2944191050 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,12198482535241511032),(1,2947413143758617360),(2,6433632694160980456),(4,-9565350076569622320),(7,1322266793976331481),(8,309467238321201703),(9,787735251496819494),(10,562665853867142460),(11,759600940109189021),(12,-3994939786787991666),(13,1519201880218378042),(14,787735251496819494),(15,2475737906569613624),(16,478268013175617791),(17,28134311387630473),(19,1519201880218378042),(22,340),(26,112527058607788392)]
private def b0wq : List (ℤ × Form) := [(12198482535241511032,TerminalTransportLossRowTable.r0.form),(2947413143758617360,TerminalTransportLossRowTable.r1.form),(6433632694160980456,TerminalTransportLossRowTable.r2.form),(-9565350076569622320,TerminalTransportLossRowTable.r4.form),(1322266793976331481,TerminalTransportLossRowTable.r7.form),(309467238321201703,TerminalTransportLossRowTable.r8.form),(787735251496819494,TerminalTransportLossRowTable.r9.form),(562665853867142460,TerminalTransportLossRowTable.r10.form),(759600940109189021,TerminalTransportLossRowTable.r11.form),(-3994939786787991666,TerminalTransportLossRowTable.r12.form),(1519201880218378042,TerminalTransportLossRowTable.r13.form),(787735251496819494,TerminalTransportLossRowTable.r14.form),(2475737906569613624,TerminalTransportLossRowTable.r15.form),(478268013175617791,TerminalTransportLossRowTable.r16.form),(28134311387630473,TerminalTransportLossRowTable.r17.form),(1519201880218378042,TerminalTransportLossRowTable.r19.form),(340,TerminalTransportLossRowTable.r22.form),(112527058607788392,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 2301928852156246833821 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,12198482535241511032),(1,2947413143758617360),(2,6433632694160980456),(4,-9565350076569622320),(7,1322266793976331481),(8,309467238321201703),(9,2306937131715197536),(10,562665853867142460),(12,-3994939786787991666),(13,1519201880218378042),(14,787735251496819494),(15,2475737906569613624),(16,478268013175617791),(17,28134311387630473),(20,759600940109189021),(22,340),(26,112527058607788392)]
private def b0wq : List (ℤ × Form) := [(12198482535241511032,TerminalTransportLossRowTable.r0.form),(2947413143758617360,TerminalTransportLossRowTable.r1.form),(6433632694160980456,TerminalTransportLossRowTable.r2.form),(-9565350076569622320,TerminalTransportLossRowTable.r4.form),(1322266793976331481,TerminalTransportLossRowTable.r7.form),(309467238321201703,TerminalTransportLossRowTable.r8.form),(2306937131715197536,TerminalTransportLossRowTable.r9.form),(562665853867142460,TerminalTransportLossRowTable.r10.form),(-3994939786787991666,TerminalTransportLossRowTable.r12.form),(1519201880218378042,TerminalTransportLossRowTable.r13.form),(787735251496819494,TerminalTransportLossRowTable.r14.form),(2475737906569613624,TerminalTransportLossRowTable.r15.form),(478268013175617791,TerminalTransportLossRowTable.r16.form),(28134311387630473,TerminalTransportLossRowTable.r17.form),(759600940109189021,TerminalTransportLossRowTable.r20.form),(340,TerminalTransportLossRowTable.r22.form),(112527058607788392,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 2301928852156246833821 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,6099234545741670476),(1,1473708881242169380),(2,3216999200424563208),(4,-4782674852289584260),(7,661132939359197283),(8,154733619059791279),(9,393867716931450892),(10,281332560991691780),(11,379800378367505503),(12,-1997469709213341238),(13,759600756735011006),(14,393867716931450892),(15,1237868952478330232),(16,239134097871659613),(17,14067338563945389),(19,759600756735011006),(23,170),(26,56262249112173556)]
private def b0wq : List (ℤ × Form) := [(6099234545741670476,TerminalTransportLossRowTable.r0.form),(1473708881242169380,TerminalTransportLossRowTable.r1.form),(3216999200424563208,TerminalTransportLossRowTable.r2.form),(-4782674852289584260,TerminalTransportLossRowTable.r4.form),(661132939359197283,TerminalTransportLossRowTable.r7.form),(154733619059791279,TerminalTransportLossRowTable.r8.form),(393867716931450892,TerminalTransportLossRowTable.r9.form),(281332560991691780,TerminalTransportLossRowTable.r10.form),(379800378367505503,TerminalTransportLossRowTable.r11.form),(-1997469709213341238,TerminalTransportLossRowTable.r12.form),(759600756735011006,TerminalTransportLossRowTable.r13.form),(393867716931450892,TerminalTransportLossRowTable.r14.form),(1237868952478330232,TerminalTransportLossRowTable.r15.form),(239134097871659613,TerminalTransportLossRowTable.r16.form),(14067338563945389,TerminalTransportLossRowTable.r17.form),(759600756735011006,TerminalTransportLossRowTable.r19.form),(170,TerminalTransportLossRowTable.r23.form),(56262249112173556,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 1190960007022333579353 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,6099234545741670476),(1,1473708881242169380),(2,3216999200424563208),(4,-4782674852289584260),(7,661132939359197283),(8,154733619059791279),(9,1153468473666461898),(10,281332560991691780),(12,-1997469709213341238),(13,759600756735011006),(14,393867716931450892),(15,1237868952478330232),(16,239134097871659613),(17,14067338563945389),(20,379800378367505503),(23,170),(26,56262249112173556)]
private def b0wq : List (ℤ × Form) := [(6099234545741670476,TerminalTransportLossRowTable.r0.form),(1473708881242169380,TerminalTransportLossRowTable.r1.form),(3216999200424563208,TerminalTransportLossRowTable.r2.form),(-4782674852289584260,TerminalTransportLossRowTable.r4.form),(661132939359197283,TerminalTransportLossRowTable.r7.form),(154733619059791279,TerminalTransportLossRowTable.r8.form),(1153468473666461898,TerminalTransportLossRowTable.r9.form),(281332560991691780,TerminalTransportLossRowTable.r10.form),(-1997469709213341238,TerminalTransportLossRowTable.r12.form),(759600756735011006,TerminalTransportLossRowTable.r13.form),(393867716931450892,TerminalTransportLossRowTable.r14.form),(1237868952478330232,TerminalTransportLossRowTable.r15.form),(239134097871659613,TerminalTransportLossRowTable.r16.form),(14067338563945389,TerminalTransportLossRowTable.r17.form),(379800378367505503,TerminalTransportLossRowTable.r20.form),(170,TerminalTransportLossRowTable.r23.form),(56262249112173556,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 1190960007022333579353 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,6099241264232263394),(1,1473706571060589190),(2,3216816345293319192),(4,-4782675035627736490),(7,661133396620864242),(8,154733619074636671),(9,393867625529591833),(10,281332926777272720),(11,379800469843591522),(12,-1997469892284276412),(13,759600939687183044),(14,393867625529591833),(15,1237868952597093368),(16,239134006454955162),(17,14067155686000311),(19,759600939687183044),(24,85),(26,56263529272634494)]
private def b0wq : List (ℤ × Form) := [(6099241264232263394,TerminalTransportLossRowTable.r0.form),(1473706571060589190,TerminalTransportLossRowTable.r1.form),(3216816345293319192,TerminalTransportLossRowTable.r2.form),(-4782675035627736490,TerminalTransportLossRowTable.r4.form),(661133396620864242,TerminalTransportLossRowTable.r7.form),(154733619074636671,TerminalTransportLossRowTable.r8.form),(393867625529591833,TerminalTransportLossRowTable.r9.form),(281332926777272720,TerminalTransportLossRowTable.r10.form),(379800469843591522,TerminalTransportLossRowTable.r11.form),(-1997469892284276412,TerminalTransportLossRowTable.r12.form),(759600939687183044,TerminalTransportLossRowTable.r13.form),(393867625529591833,TerminalTransportLossRowTable.r14.form),(1237868952597093368,TerminalTransportLossRowTable.r15.form),(239134006454955162,TerminalTransportLossRowTable.r16.form),(14067155686000311,TerminalTransportLossRowTable.r17.form),(759600939687183044,TerminalTransportLossRowTable.r19.form),(85,TerminalTransportLossRowTable.r24.form),(56263529272634494,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 1150964425345607752407 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,6099241264232263394),(1,1473706571060589190),(2,3216816345293319192),(4,-4782675035627736490),(7,661133396620864242),(8,154733619074636671),(9,1153468565216774877),(10,281332926777272720),(12,-1997469892284276412),(13,759600939687183044),(14,393867625529591833),(15,1237868952597093368),(16,239134006454955162),(17,14067155686000311),(20,379800469843591522),(24,85),(26,56263529272634494)]
private def b0wq : List (ℤ × Form) := [(6099241264232263394,TerminalTransportLossRowTable.r0.form),(1473706571060589190,TerminalTransportLossRowTable.r1.form),(3216816345293319192,TerminalTransportLossRowTable.r2.form),(-4782675035627736490,TerminalTransportLossRowTable.r4.form),(661133396620864242,TerminalTransportLossRowTable.r7.form),(154733619074636671,TerminalTransportLossRowTable.r8.form),(1153468565216774877,TerminalTransportLossRowTable.r9.form),(281332926777272720,TerminalTransportLossRowTable.r10.form),(-1997469892284276412,TerminalTransportLossRowTable.r12.form),(759600939687183044,TerminalTransportLossRowTable.r13.form),(393867625529591833,TerminalTransportLossRowTable.r14.form),(1237868952597093368,TerminalTransportLossRowTable.r15.form),(239134006454955162,TerminalTransportLossRowTable.r16.form),(14067155686000311,TerminalTransportLossRowTable.r17.form),(379800469843591522,TerminalTransportLossRowTable.r20.form),(85,TerminalTransportLossRowTable.r24.form),(56263529272634494,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 1150964425345607752407 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,12198469084706356708),(1,2947417760846899780),(2,6433998397274784344),(4,-9565349699265019180),(7,1322265877983791569),(8,309467237947654197),(9,787735433425265956),(10,562665121670786540),(11,759600756313005029),(12,-3994939416207243634),(13,1519201512626010058),(14,787735433425265956),(15,2475737903581233576),(16,478268195477611759),(17,28134677112260927),(19,1519201512626010058),(25,170),(26,112524498161827708)]
private def b0wq : List (ℤ × Form) := [(12198469084706356708,TerminalTransportLossRowTable.r0.form),(2947417760846899780,TerminalTransportLossRowTable.r1.form),(6433998397274784344,TerminalTransportLossRowTable.r2.form),(-9565349699265019180,TerminalTransportLossRowTable.r4.form),(1322265877983791569,TerminalTransportLossRowTable.r7.form),(309467237947654197,TerminalTransportLossRowTable.r8.form),(787735433425265956,TerminalTransportLossRowTable.r9.form),(562665121670786540,TerminalTransportLossRowTable.r10.form),(759600756313005029,TerminalTransportLossRowTable.r11.form),(-3994939416207243634,TerminalTransportLossRowTable.r12.form),(1519201512626010058,TerminalTransportLossRowTable.r13.form),(787735433425265956,TerminalTransportLossRowTable.r14.form),(2475737903581233576,TerminalTransportLossRowTable.r15.form),(478268195477611759,TerminalTransportLossRowTable.r16.form),(28134677112260927,TerminalTransportLossRowTable.r17.form),(1519201512626010058,TerminalTransportLossRowTable.r19.form),(170,TerminalTransportLossRowTable.r25.form),(112524498161827708,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 2381920012579635829699 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,12198469084706356708),(1,2947417760846899780),(2,6433998397274784344),(4,-9565349699265019180),(7,1322265877983791569),(8,309467237947654197),(9,2306936946051276014),(10,562665121670786540),(12,-3994939416207243634),(13,1519201512626010058),(14,787735433425265956),(15,2475737903581233576),(16,478268195477611759),(17,28134677112260927),(20,759600756313005029),(25,170),(26,112524498161827708)]
private def b0wq : List (ℤ × Form) := [(12198469084706356708,TerminalTransportLossRowTable.r0.form),(2947417760846899780,TerminalTransportLossRowTable.r1.form),(6433998397274784344,TerminalTransportLossRowTable.r2.form),(-9565349699265019180,TerminalTransportLossRowTable.r4.form),(1322265877983791569,TerminalTransportLossRowTable.r7.form),(309467237947654197,TerminalTransportLossRowTable.r8.form),(2306936946051276014,TerminalTransportLossRowTable.r9.form),(562665121670786540,TerminalTransportLossRowTable.r10.form),(-3994939416207243634,TerminalTransportLossRowTable.r12.form),(1519201512626010058,TerminalTransportLossRowTable.r13.form),(787735433425265956,TerminalTransportLossRowTable.r14.form),(2475737903581233576,TerminalTransportLossRowTable.r15.form),(478268195477611759,TerminalTransportLossRowTable.r16.form),(28134677112260927,TerminalTransportLossRowTable.r17.form),(759600756313005029,TerminalTransportLossRowTable.r20.form),(170,TerminalTransportLossRowTable.r25.form),(112524498161827708,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 2381920012579635829699 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
end terminalTransportLoss
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLoss

-- merged module BetaKernelTerminalTransportLossRows
section Merged_BetaKernelTerminalTransportLossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss
open TerminalTransportLossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLoss.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLoss.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLoss.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (36773 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLoss.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLoss.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLoss.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433613 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLoss.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLoss.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLoss.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLoss.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLoss.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLoss.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLoss.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLoss.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLoss.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLoss.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLoss.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((56 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((48 : ℚ) * ((x 17) + (x 19))) + ((7 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((8 : ℚ) * (x 7)) + ((-336 : ℚ) * (x 6)) + ((232 : ℚ) * (x 5)) + ((336 : ℚ) * (x 4))))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLoss.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((212745599 : ℚ) + ((-(300 : ℚ)) * (x 4)) + ((-(300 : ℚ)) * (x 5)) + ((4950 : ℚ) * (x 6)) + ((-(300 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLoss.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLoss.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLoss.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((217988474 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(300 : ℚ)) * (x 4)) + ((-(300 : ℚ)) * (x 5)) + ((4950 : ℚ) * (x 6)) + ((-(300 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLoss.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(155128375441733959476442 : ℚ)) + ((28133382578145948 : ℚ) * (x 2)) + ((76919686781755546 : ℚ) * (x 4)) + ((38457174297465046 : ℚ) * (x 5)) + ((-(26752814990892446 : ℚ)) * (x 6)) + ((59923192550 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLoss.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(155128134432460375120802 : ℚ)) + ((28133381484056378 : ℚ) * (x 2)) + ((76919707457142726 : ℚ) * (x 4)) + ((38457196468629726 : ℚ) * (x 5)) + ((-(26751694171285056 : ℚ)) * (x 6)) + ((83589924800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLoss.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(310256750711102013688630 : ℚ)) + ((56266765125032194 : ℚ) * (x 2)) + ((153839373478044090 : ℚ) * (x 4)) + ((76914348552199590 : ℚ) * (x 5)) + ((-(53505629952059388 : ℚ)) * (x 6)) + ((119846385100 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLoss.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(310256268692554844977350 : ℚ)) + ((56266762936853054 : ℚ) * (x 2)) + ((153839414828818450 : ℚ) * (x 4)) + ((76914392894528950 : ℚ) * (x 5)) + ((-(53503388312844608 : ℚ)) * (x 6)) + ((167179849600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLoss.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((8 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((7 : ℚ) * ((x 17) + (x 19))) + ((x 15) - ((2 : ℚ) * (x 19))) + ((-2 : ℚ) * (x 7)) + ((-54 : ℚ) * (x 6)) + ((32 : ℚ) * (x 5)) + ((40 : ℚ) * (x 4))))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLoss.Holds x 26 := by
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
  row26 : Predicate26 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate18 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact e26
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate18 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx h
  · exact e26
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate21 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx p
  · exact e26
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate21 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx p
  · exact e26
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate22 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx p
  · exact e26
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
  · exact e26
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate23 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate23 x hx p
  · exact e26
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
  · exact e26
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate24 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate24 x hx p
  · exact e26
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
  · exact e26
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate25 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate25 x hx p
  · exact e26
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
  · exact e26
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i := by
    suffices proof : ∀ i : Fin 18, BetaKernel.terminalTransportLoss.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h
  · exact exclude_case0 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case1 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case2 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case3 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case4 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case5 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case6 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case7 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case8 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case9 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case10 x hx rows (predicate26 x hx source.row26) p h
  · exact exclude_case11 x hx rows (predicate26 x hx source.row26) p h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss

end Merged_BetaKernelTerminalTransportLossRows
