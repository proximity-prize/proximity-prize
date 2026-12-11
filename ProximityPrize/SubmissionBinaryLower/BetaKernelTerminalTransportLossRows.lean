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
def r3 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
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
def r17 : Row := ⟨(n 58720256 (n 0 (n 0 (n 0 (n (-15) z z) z) (n (-56) (n (-18) z z) z)) (n (-282) (n 0 (n (-48) z z) z) (n 56 z z))) (n 0 (n (-304) z z) (n 252 (n (-56) z z) z))), .le⟩
def r18 : Row := ⟨(n 130501049 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 9400 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 135743924 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 9400 z z))), .lt⟩
def r22 : Row := ⟨(n (-780368760671932901605542) (n 0 (n 0 (n 262450233400 z z) z) (n 194118326883081146 z z)) (n 141462008296270148 (n 388250892081565296 z z) (n (-123020973479036846) z z))), .le⟩
def r23 : Row := ⟨(n (-780365004977097170823930) (n 0 (n 0 (n 510051912800 z z) z) (n 194118560975058890 z z)) (n 141461998451141117 (n 388251112662832190 z z) (n (-123002535598669684) z z))), .le⟩
def r24 : Row := ⟨(n (-1560737520816586208928280) (n 0 (n 0 (n 524900466800 z z) z) (n 388236653635000140 z z)) (n 282924016496956519 (n 776501783900796490 z z) (n (-246041946874951138) z z))), .le⟩
def r25 : Row := ⟨(n (-1560730009426914747365056) (n 0 (n 0 (n 1020103825600 z z) z) (n 388237121818955628 z z)) (n 282923996806698457 (n 776502225063330278 z z) (n (-246005071114216814) z z))), .le⟩
def r26 : Row := ⟨(n 11534336 (n 0 (n 0 (n 0 (n (-15) z z) z) (n 0 (n (-11) z z) z)) (n (-56) (n 0 (n (-30) z z) z) z)) (n 0 (n (-60) z z) (n 26 (n (-6) (n 11 z z) z) (n (-22) z z)))), .le⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r28 : Row := ⟨(n 29360128 (n 0 (n 0 z (n (-52) (n (-2) z z) z)) (n (-136) (n 0 (n (-26) z z) z) (n 52 z z))) (n 0 (n (-144) z z) (n 76 (n (-14) (n (-24) z z) z) (n 48 z z)))), .le⟩
def r29 : Row := ⟨(n 1160773632 (n 0 (n 0 (n 0 (n (-14) z z) z) (n (-1208) (n (-475) z z) z)) (n (-5668) (n 0 (n (-604) z z) z) (n 1208 z z))) (n 0 (n (-6120) z z) (n 6120 (n (-1248) (n (-101) z z) z) (n 160 z z)))), .le⟩
def r30 : Row := ⟨(n 50331648 (n 0 (n 0 z (n (-52) (n (-22) z z) z)) (n (-246) (n 0 (n (-26) z z) z) (n 52 z z))) (n 0 (n (-264) z z) (n 236 (n (-54) (n (-4) z z) z) (n 8 z z)))), .le⟩
end TerminalTransportLossRowTable
namespace terminalTransportLoss
open TerminalTransportLossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19,26,27,28,29,30].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,20,26,27,28,29,30].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [19,21,26,27,28,29,30].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [20,21,26,27,28,29,30].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [19,22,26,27,28,29,30].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [20,22,26,27,28,29,30].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [19,23,26,27,28,29,30].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [20,23,26,27,28,29,30].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [19,24,26,27,28,29,30].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [20,24,26,27,28,29,30].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [19,25,26,27,28,29,30].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [20,25,26,27,28,29,30].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,2000),(2,364240),(3,13200),(5,-44640),(6,22320),(7,2150),(8,2960),(9,3740),(11,2150),(12,-7420),(13,4300),(14,3740),(15,3120),(16,780),(18,33),(19,4300),(26,380),(28,60)]
private def b0wq : List (ℤ × Form) := [(2000,TerminalTransportLossRowTable.r1.form),(364240,TerminalTransportLossRowTable.r2.form),(13200,TerminalTransportLossRowTable.r3.form),(-44640,TerminalTransportLossRowTable.r5.form),(22320,TerminalTransportLossRowTable.r6.form),(2150,TerminalTransportLossRowTable.r7.form),(2960,TerminalTransportLossRowTable.r8.form),(3740,TerminalTransportLossRowTable.r9.form),(2150,TerminalTransportLossRowTable.r11.form),(-7420,TerminalTransportLossRowTable.r12.form),(4300,TerminalTransportLossRowTable.r13.form),(3740,TerminalTransportLossRowTable.r14.form),(3120,TerminalTransportLossRowTable.r15.form),(780,TerminalTransportLossRowTable.r16.form),(33,TerminalTransportLossRowTable.r18.form),(4300,TerminalTransportLossRowTable.r19.form),(380,TerminalTransportLossRowTable.r26.form),(60,TerminalTransportLossRowTable.r28.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 187588607 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(1,2000),(2,364240),(3,13200),(5,-44640),(6,22320),(7,2150),(8,2960),(9,8040),(12,-7420),(13,4300),(14,3740),(15,3120),(16,780),(18,33),(20,2150),(26,380),(28,60)]
private def b1wq : List (ℤ × Form) := [(2000,TerminalTransportLossRowTable.r1.form),(364240,TerminalTransportLossRowTable.r2.form),(13200,TerminalTransportLossRowTable.r3.form),(-44640,TerminalTransportLossRowTable.r5.form),(22320,TerminalTransportLossRowTable.r6.form),(2150,TerminalTransportLossRowTable.r7.form),(2960,TerminalTransportLossRowTable.r8.form),(8040,TerminalTransportLossRowTable.r9.form),(-7420,TerminalTransportLossRowTable.r12.form),(4300,TerminalTransportLossRowTable.r13.form),(3740,TerminalTransportLossRowTable.r14.form),(3120,TerminalTransportLossRowTable.r15.form),(780,TerminalTransportLossRowTable.r16.form),(33,TerminalTransportLossRowTable.r18.form),(2150,TerminalTransportLossRowTable.r20.form),(380,TerminalTransportLossRowTable.r26.form),(60,TerminalTransportLossRowTable.r28.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 187588607 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(1,39800),(2,7283356),(3,264000),(4,660),(5,-889656),(6,444828),(7,42785),(8,58904),(9,74426),(11,42785),(12,-147658),(13,85570),(14,74426),(15,62088),(16,15522),(19,85570),(21,660),(26,7562),(28,1194)]
private def b2wq : List (ℤ × Form) := [(39800,TerminalTransportLossRowTable.r1.form),(7283356,TerminalTransportLossRowTable.r2.form),(264000,TerminalTransportLossRowTable.r3.form),(660,TerminalTransportLossRowTable.r4.form),(-889656,TerminalTransportLossRowTable.r5.form),(444828,TerminalTransportLossRowTable.r6.form),(42785,TerminalTransportLossRowTable.r7.form),(58904,TerminalTransportLossRowTable.r8.form),(74426,TerminalTransportLossRowTable.r9.form),(42785,TerminalTransportLossRowTable.r11.form),(-147658,TerminalTransportLossRowTable.r12.form),(85570,TerminalTransportLossRowTable.r13.form),(74426,TerminalTransportLossRowTable.r14.form),(62088,TerminalTransportLossRowTable.r15.form),(15522,TerminalTransportLossRowTable.r16.form),(85570,TerminalTransportLossRowTable.r19.form),(660,TerminalTransportLossRowTable.r21.form),(7562,TerminalTransportLossRowTable.r26.form),(1194,TerminalTransportLossRowTable.r28.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 3818690021 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(1,39800),(2,7283356),(3,264000),(4,660),(5,-889656),(6,444828),(7,42785),(8,58904),(9,159996),(12,-147658),(13,85570),(14,74426),(15,62088),(16,15522),(20,42785),(21,660),(26,7562),(28,1194)]
private def b3wq : List (ℤ × Form) := [(39800,TerminalTransportLossRowTable.r1.form),(7283356,TerminalTransportLossRowTable.r2.form),(264000,TerminalTransportLossRowTable.r3.form),(660,TerminalTransportLossRowTable.r4.form),(-889656,TerminalTransportLossRowTable.r5.form),(444828,TerminalTransportLossRowTable.r6.form),(42785,TerminalTransportLossRowTable.r7.form),(58904,TerminalTransportLossRowTable.r8.form),(159996,TerminalTransportLossRowTable.r9.form),(-147658,TerminalTransportLossRowTable.r12.form),(85570,TerminalTransportLossRowTable.r13.form),(74426,TerminalTransportLossRowTable.r14.form),(62088,TerminalTransportLossRowTable.r15.form),(15522,TerminalTransportLossRowTable.r16.form),(42785,TerminalTransportLossRowTable.r20.form),(660,TerminalTransportLossRowTable.r21.form),(7562,TerminalTransportLossRowTable.r26.form),(1194,TerminalTransportLossRowTable.r28.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 3818690021 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(0,610428484251010889400),(1,23974059429337765900),(4,-458053982863322739224),(7,37617493672567242235),(8,43041585483723519912),(9,65191669204284192958),(11,37617493672567242235),(12,-163835322227377176654),(13,75234987345134484470),(14,65191669204284192958),(15,88600334882242692184),(16,22150083720560673046),(19,75234987345134484470),(22,3238),(26,4931760359182443886),(27,849813855749200),(28,824956683571830710),(30,878895910317451832)]
private def b4wq : List (ℤ × Form) := [(610428484251010889400,TerminalTransportLossRowTable.r0.form),(23974059429337765900,TerminalTransportLossRowTable.r1.form),(-458053982863322739224,TerminalTransportLossRowTable.r4.form),(37617493672567242235,TerminalTransportLossRowTable.r7.form),(43041585483723519912,TerminalTransportLossRowTable.r8.form),(65191669204284192958,TerminalTransportLossRowTable.r9.form),(37617493672567242235,TerminalTransportLossRowTable.r11.form),(-163835322227377176654,TerminalTransportLossRowTable.r12.form),(75234987345134484470,TerminalTransportLossRowTable.r13.form),(65191669204284192958,TerminalTransportLossRowTable.r14.form),(88600334882242692184,TerminalTransportLossRowTable.r15.form),(22150083720560673046,TerminalTransportLossRowTable.r16.form),(75234987345134484470,TerminalTransportLossRowTable.r19.form),(3238,TerminalTransportLossRowTable.r22.form),(4931760359182443886,TerminalTransportLossRowTable.r26.form),(849813855749200,TerminalTransportLossRowTable.r27.form),(824956683571830710,TerminalTransportLossRowTable.r28.form),(878895910317451832,TerminalTransportLossRowTable.r30.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 28105729441906023321055 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(0,610428484251010889400),(1,23974059429337765900),(4,-458053982863322739224),(7,37617493672567242235),(8,43041585483723519912),(9,140426656549418677428),(12,-163835322227377176654),(13,75234987345134484470),(14,65191669204284192958),(15,88600334882242692184),(16,22150083720560673046),(20,37617493672567242235),(22,3238),(26,4931760359182443886),(27,849813855749200),(28,824956683571830710),(30,878895910317451832)]
private def b5wq : List (ℤ × Form) := [(610428484251010889400,TerminalTransportLossRowTable.r0.form),(23974059429337765900,TerminalTransportLossRowTable.r1.form),(-458053982863322739224,TerminalTransportLossRowTable.r4.form),(37617493672567242235,TerminalTransportLossRowTable.r7.form),(43041585483723519912,TerminalTransportLossRowTable.r8.form),(140426656549418677428,TerminalTransportLossRowTable.r9.form),(-163835322227377176654,TerminalTransportLossRowTable.r12.form),(75234987345134484470,TerminalTransportLossRowTable.r13.form),(65191669204284192958,TerminalTransportLossRowTable.r14.form),(88600334882242692184,TerminalTransportLossRowTable.r15.form),(22150083720560673046,TerminalTransportLossRowTable.r16.form),(37617493672567242235,TerminalTransportLossRowTable.r20.form),(3238,TerminalTransportLossRowTable.r22.form),(4931760359182443886,TerminalTransportLossRowTable.r26.form),(849813855749200,TerminalTransportLossRowTable.r27.form),(824956683571830710,TerminalTransportLossRowTable.r28.form),(878895910317451832,TerminalTransportLossRowTable.r30.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 28105729441906023321055 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(0,2441720512439380905512),(1,95900396305875874862),(4,-1832215803939179747384),(7,150485186835432311510),(8,172207759061210173492),(9,260793712908713188928),(11,150485186835432311510),(12,-655314189060876684764),(13,300970373670864623020),(14,260793712908713188928),(15,354343815390012061744),(16,88585953847503015436),(19,300970373670864623020),(23,12952),(26,19733748335804584376),(27,6606192374585600),(28,3300777457476468485),(30,3513526684639148087)]
private def b6wq : List (ℤ × Form) := [(2441720512439380905512,TerminalTransportLossRowTable.r0.form),(95900396305875874862,TerminalTransportLossRowTable.r1.form),(-1832215803939179747384,TerminalTransportLossRowTable.r4.form),(150485186835432311510,TerminalTransportLossRowTable.r7.form),(172207759061210173492,TerminalTransportLossRowTable.r8.form),(260793712908713188928,TerminalTransportLossRowTable.r9.form),(150485186835432311510,TerminalTransportLossRowTable.r11.form),(-655314189060876684764,TerminalTransportLossRowTable.r12.form),(300970373670864623020,TerminalTransportLossRowTable.r13.form),(260793712908713188928,TerminalTransportLossRowTable.r14.form),(354343815390012061744,TerminalTransportLossRowTable.r15.form),(88585953847503015436,TerminalTransportLossRowTable.r16.form),(300970373670864623020,TerminalTransportLossRowTable.r19.form),(12952,TerminalTransportLossRowTable.r23.form),(19733748335804584376,TerminalTransportLossRowTable.r26.form),(6606192374585600,TerminalTransportLossRowTable.r27.form),(3300777457476468485,TerminalTransportLossRowTable.r28.form),(3513526684639148087,TerminalTransportLossRowTable.r30.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 162141005045965117421906 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(0,2441720512439380905512),(1,95900396305875874862),(4,-1832215803939179747384),(7,150485186835432311510),(8,172207759061210173492),(9,561764086579577811948),(12,-655314189060876684764),(13,300970373670864623020),(14,260793712908713188928),(15,354343815390012061744),(16,88585953847503015436),(20,150485186835432311510),(23,12952),(26,19733748335804584376),(27,6606192374585600),(28,3300777457476468485),(30,3513526684639148087)]
private def b7wq : List (ℤ × Form) := [(2441720512439380905512,TerminalTransportLossRowTable.r0.form),(95900396305875874862,TerminalTransportLossRowTable.r1.form),(-1832215803939179747384,TerminalTransportLossRowTable.r4.form),(150485186835432311510,TerminalTransportLossRowTable.r7.form),(172207759061210173492,TerminalTransportLossRowTable.r8.form),(561764086579577811948,TerminalTransportLossRowTable.r9.form),(-655314189060876684764,TerminalTransportLossRowTable.r12.form),(300970373670864623020,TerminalTransportLossRowTable.r13.form),(260793712908713188928,TerminalTransportLossRowTable.r14.form),(354343815390012061744,TerminalTransportLossRowTable.r15.form),(88585953847503015436,TerminalTransportLossRowTable.r16.form),(150485186835432311510,TerminalTransportLossRowTable.r20.form),(12952,TerminalTransportLossRowTable.r23.form),(19733748335804584376,TerminalTransportLossRowTable.r26.form),(6606192374585600,TerminalTransportLossRowTable.r27.form),(3300777457476468485,TerminalTransportLossRowTable.r28.form),(3513526684639148087,TerminalTransportLossRowTable.r30.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 162141005045965117421906 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(0,4883427872358273395704),(1,191792475369915705154),(4,-3664431861668580834088),(7,300939949278866876870),(8,344332683753455920044),(9,521533353458076068696),(11,300939949278866876870),(12,-1310682577376214348348),(13,601879898557733753740),(14,521533353458076068696),(15,708802678818480594608),(16,177200669704620148652),(19,601879898557733753740),(24,12952),(26,39454082860129958432),(27,6798510845993600),(28,6599653466344955875),(30,7031167280164286329)]
private def b8wq : List (ℤ × Form) := [(4883427872358273395704,TerminalTransportLossRowTable.r0.form),(191792475369915705154,TerminalTransportLossRowTable.r1.form),(-3664431861668580834088,TerminalTransportLossRowTable.r4.form),(300939949278866876870,TerminalTransportLossRowTable.r7.form),(344332683753455920044,TerminalTransportLossRowTable.r8.form),(521533353458076068696,TerminalTransportLossRowTable.r9.form),(300939949278866876870,TerminalTransportLossRowTable.r11.form),(-1310682577376214348348,TerminalTransportLossRowTable.r12.form),(601879898557733753740,TerminalTransportLossRowTable.r13.form),(521533353458076068696,TerminalTransportLossRowTable.r14.form),(708802678818480594608,TerminalTransportLossRowTable.r15.form),(177200669704620148652,TerminalTransportLossRowTable.r16.form),(601879898557733753740,TerminalTransportLossRowTable.r19.form),(12952,TerminalTransportLossRowTable.r24.form),(39454082860129958432,TerminalTransportLossRowTable.r26.form),(6798510845993600,TerminalTransportLossRowTable.r27.form),(6599653466344955875,TerminalTransportLossRowTable.r28.form),(7031167280164286329,TerminalTransportLossRowTable.r30.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 224845835407629094139002 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(0,4883427872358273395704),(1,191792475369915705154),(4,-3664431861668580834088),(7,300939949278866876870),(8,344332683753455920044),(9,1123413252015809822436),(12,-1310682577376214348348),(13,601879898557733753740),(14,521533353458076068696),(15,708802678818480594608),(16,177200669704620148652),(20,300939949278866876870),(24,12952),(26,39454082860129958432),(27,6798510845993600),(28,6599653466344955875),(30,7031167280164286329)]
private def b9wq : List (ℤ × Form) := [(4883427872358273395704,TerminalTransportLossRowTable.r0.form),(191792475369915705154,TerminalTransportLossRowTable.r1.form),(-3664431861668580834088,TerminalTransportLossRowTable.r4.form),(300939949278866876870,TerminalTransportLossRowTable.r7.form),(344332683753455920044,TerminalTransportLossRowTable.r8.form),(1123413252015809822436,TerminalTransportLossRowTable.r9.form),(-1310682577376214348348,TerminalTransportLossRowTable.r12.form),(601879898557733753740,TerminalTransportLossRowTable.r13.form),(521533353458076068696,TerminalTransportLossRowTable.r14.form),(708802678818480594608,TerminalTransportLossRowTable.r15.form),(177200669704620148652,TerminalTransportLossRowTable.r16.form),(300939949278866876870,TerminalTransportLossRowTable.r20.form),(12952,TerminalTransportLossRowTable.r24.form),(39454082860129958432,TerminalTransportLossRowTable.r26.form),(6798510845993600,TerminalTransportLossRowTable.r27.form),(6599653466344955875,TerminalTransportLossRowTable.r28.form),(7031167280164286329,TerminalTransportLossRowTable.r30.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 224845835407629094139002 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(0,4883441023228948091528),(1,191800792546965327678),(4,-3664431606640358415064),(7,300970373569193562010),(8,344415518006088107732),(9,521587425641228902888),(11,300970373569193562010),(12,-1310628377678950304644),(13,601940747138387124020),(14,521587425641228902888),(15,708687630540563180624),(16,177171907635140795156),(19,601940747138387124020),(25,12952),(26,39467496658279576096),(27,13212384749171200),(28,6601554912723247165),(30,7027053366902967847)]
private def b10wq : List (ℤ × Form) := [(4883441023228948091528,TerminalTransportLossRowTable.r0.form),(191800792546965327678,TerminalTransportLossRowTable.r1.form),(-3664431606640358415064,TerminalTransportLossRowTable.r4.form),(300970373569193562010,TerminalTransportLossRowTable.r7.form),(344415518006088107732,TerminalTransportLossRowTable.r8.form),(521587425641228902888,TerminalTransportLossRowTable.r9.form),(300970373569193562010,TerminalTransportLossRowTable.r11.form),(-1310628377678950304644,TerminalTransportLossRowTable.r12.form),(601940747138387124020,TerminalTransportLossRowTable.r13.form),(521587425641228902888,TerminalTransportLossRowTable.r14.form),(708687630540563180624,TerminalTransportLossRowTable.r15.form),(177171907635140795156,TerminalTransportLossRowTable.r16.form),(601940747138387124020,TerminalTransportLossRowTable.r19.form),(12952,TerminalTransportLossRowTable.r25.form),(39467496658279576096,TerminalTransportLossRowTable.r26.form),(13212384749171200,TerminalTransportLossRowTable.r27.form),(6601554912723247165,TerminalTransportLossRowTable.r28.form),(7027053366902967847,TerminalTransportLossRowTable.r30.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 324282009964311142414374 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(0,4883441023228948091528),(1,191800792546965327678),(4,-3664431606640358415064),(7,300970373569193562010),(8,344415518006088107732),(9,1123528172779616026908),(12,-1310628377678950304644),(13,601940747138387124020),(14,521587425641228902888),(15,708687630540563180624),(16,177171907635140795156),(20,300970373569193562010),(25,12952),(26,39467496658279576096),(27,13212384749171200),(28,6601554912723247165),(30,7027053366902967847)]
private def b11wq : List (ℤ × Form) := [(4883441023228948091528,TerminalTransportLossRowTable.r0.form),(191800792546965327678,TerminalTransportLossRowTable.r1.form),(-3664431606640358415064,TerminalTransportLossRowTable.r4.form),(300970373569193562010,TerminalTransportLossRowTable.r7.form),(344415518006088107732,TerminalTransportLossRowTable.r8.form),(1123528172779616026908,TerminalTransportLossRowTable.r9.form),(-1310628377678950304644,TerminalTransportLossRowTable.r12.form),(601940747138387124020,TerminalTransportLossRowTable.r13.form),(521587425641228902888,TerminalTransportLossRowTable.r14.form),(708687630540563180624,TerminalTransportLossRowTable.r15.form),(177171907635140795156,TerminalTransportLossRowTable.r16.form),(300970373569193562010,TerminalTransportLossRowTable.r20.form),(12952,TerminalTransportLossRowTable.r25.form),(39467496658279576096,TerminalTransportLossRowTable.r26.form),(13212384749171200,TerminalTransportLossRowTable.r27.form),(6601554912723247165,TerminalTransportLossRowTable.r28.form),(7027053366902967847,TerminalTransportLossRowTable.r30.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 324282009964311142414374 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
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
def Predicate17 (x : ℕ → ℚ) : Prop := (((58720256 : ℚ) + ((-(304 : ℚ)) * (x 4)) + ((-(282 : ℚ)) * (x 5)) + ((252 : ℚ) * (x 6)) + ((-(56 : ℚ)) * (x 10)) + ((-(56 : ℚ)) * (x 11)) + ((56 : ℚ) * (x 13)) + ((-(15 : ℚ)) * (x 15)) + ((-(48 : ℚ)) * (x 17)) + ((-(18 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLoss.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((130501049 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((9400 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate21 (x : ℕ → ℚ) : Prop := (((135743924 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((9400 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLoss.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(780368760671932901605542 : ℚ)) + ((141462008296270148 : ℚ) * (x 2)) + ((388250892081565296 : ℚ) * (x 4)) + ((194118326883081146 : ℚ) * (x 5)) + ((-(123020973479036846 : ℚ)) * (x 6)) + ((262450233400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLoss.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(780365004977097170823930 : ℚ)) + ((141461998451141117 : ℚ) * (x 2)) + ((388251112662832190 : ℚ) * (x 4)) + ((194118560975058890 : ℚ) * (x 5)) + ((-(123002535598669684 : ℚ)) * (x 6)) + ((510051912800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLoss.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(1560737520816586208928280 : ℚ)) + ((282924016496956519 : ℚ) * (x 2)) + ((776501783900796490 : ℚ) * (x 4)) + ((388236653635000140 : ℚ) * (x 5)) + ((-(246041946874951138 : ℚ)) * (x 6)) + ((524900466800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLoss.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1560730009426914747365056 : ℚ)) + ((282923996806698457 : ℚ) * (x 2)) + ((776502225063330278 : ℚ) * (x 4)) + ((388237121818955628 : ℚ) * (x 5)) + ((-(246005071114216814 : ℚ)) * (x 6)) + ((1020103825600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLoss.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((11534336 : ℚ) + ((-(60 : ℚ)) * (x 4)) + ((-(56 : ℚ)) * (x 5)) + ((26 : ℚ) * (x 6)) + ((-(6 : ℚ)) * (x 10)) + ((-(22 : ℚ)) * (x 14)) + ((-(15 : ℚ)) * (x 15)) + ((-(30 : ℚ)) * (x 17)) + ((11 : ℚ) * (x 18)) + ((-(11 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLoss.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 7))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportLoss.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((29360128 : ℚ) + ((-(144 : ℚ)) * (x 4)) + ((-(136 : ℚ)) * (x 5)) + ((76 : ℚ) * (x 6)) + ((-(14 : ℚ)) * (x 10)) + ((-(52 : ℚ)) * (x 11)) + ((52 : ℚ) * (x 13)) + ((48 : ℚ) * (x 14)) + ((-(26 : ℚ)) * (x 17)) + ((-(24 : ℚ)) * (x 18)) + ((-(2 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportLoss.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((1160773632 : ℚ) + ((-(6120 : ℚ)) * (x 4)) + ((-(5668 : ℚ)) * (x 5)) + ((6120 : ℚ) * (x 6)) + ((-(1248 : ℚ)) * (x 10)) + ((-(1208 : ℚ)) * (x 11)) + ((1208 : ℚ) * (x 13)) + ((160 : ℚ) * (x 14)) + ((-(14 : ℚ)) * (x 15)) + ((-(604 : ℚ)) * (x 17)) + ((-(101 : ℚ)) * (x 18)) + ((-(475 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalTransportLoss.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((50331648 : ℚ) + ((-(264 : ℚ)) * (x 4)) + ((-(246 : ℚ)) * (x 5)) + ((236 : ℚ) * (x 6)) + ((-(54 : ℚ)) * (x 10)) + ((-(52 : ℚ)) * (x 11)) + ((52 : ℚ) * (x 13)) + ((8 : ℚ) * (x 14)) + ((-(26 : ℚ)) * (x 17)) + ((-(4 : ℚ)) * (x 18)) + ((-(22 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.terminalTransportLoss.Holds x 30 := by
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
  row26 : Predicate26 x
  row27 : Predicate27 x
  row28 : Predicate28 x
  row29 : Predicate29 x
  row30 : Predicate30 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx h
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate23 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate24 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate19 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate25 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x)
    (r26 : Predicate26 x) (r27 : Predicate27 x) (r28 : Predicate28 x) (r29 : Predicate29 x) (r30 : Predicate30 x) : False := by
  apply BetaKernel.terminalTransportLoss.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
  · exact predicate26 x hx r26
  · exact predicate27 x hx r27
  · exact predicate28 x hx r28
  · exact predicate29 x hx r29
  · exact predicate30 x hx r30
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
  · exact exclude_case0 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case1 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case2 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case3 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case4 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case5 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case6 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case7 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case8 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case9 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case10 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
  · exact exclude_case11 x hx rows p h source.row26 source.row27 source.row28 source.row29 source.row30
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss

end Merged_BetaKernelTerminalTransportLossRows
