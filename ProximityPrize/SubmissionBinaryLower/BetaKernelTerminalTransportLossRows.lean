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
def r3 : Row := ⟨(n (-40659) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433533) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 210447319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 215690194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r22 : Row := ⟨(n (-23888263069523649583652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r23 : Row := ⟨(n (-23888229571294894695738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r24 : Row := ⟨(n (-47776526115158992525270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r25 : Row := ⟨(n (-47776459118701482749442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
def r26 : Row := ⟨(n 11534336 (n 0 (n 0 (n 0 (n (-15) z z) z) (n 0 (n (-11) z z) z)) (n (-56) (n 0 (n (-30) z z) z) z)) (n 0 (n (-60) z z) (n 26 (n (-6) (n 11 z z) z) (n (-22) z z)))), .le⟩
def r27 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
end TerminalTransportLossRowTable
namespace terminalTransportLoss
open TerminalTransportLossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19,26,27].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,20,26,27].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [19,21,26,27].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [20,21,26,27].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [19,22,26,27].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [20,22,26,27].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [19,23,26,27].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [20,23,26,27].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [19,24,26,27].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [20,24,26,27].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [19,25,26,27].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [20,25,26,27].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,1060),(2,104540),(3,6240),(5,-21360),(6,10680),(7,820),(8,850),(9,1420),(11,820),(12,-3320),(13,1640),(14,1420),(15,1680),(16,570),(17,30),(18,39),(19,1640),(26,100)]
private def b0wq : List (ℤ × Form) := [(1060,TerminalTransportLossRowTable.r1.form),(104540,TerminalTransportLossRowTable.r2.form),(6240,TerminalTransportLossRowTable.r3.form),(-21360,TerminalTransportLossRowTable.r5.form),(10680,TerminalTransportLossRowTable.r6.form),(820,TerminalTransportLossRowTable.r7.form),(850,TerminalTransportLossRowTable.r8.form),(1420,TerminalTransportLossRowTable.r9.form),(820,TerminalTransportLossRowTable.r11.form),(-3320,TerminalTransportLossRowTable.r12.form),(1640,TerminalTransportLossRowTable.r13.form),(1420,TerminalTransportLossRowTable.r14.form),(1680,TerminalTransportLossRowTable.r15.form),(570,TerminalTransportLossRowTable.r16.form),(30,TerminalTransportLossRowTable.r17.form),(39,TerminalTransportLossRowTable.r18.form),(1640,TerminalTransportLossRowTable.r19.form),(100,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 6238669081 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,1060),(2,104540),(3,6240),(5,-21360),(6,10680),(7,820),(8,850),(9,3060),(12,-3320),(13,1640),(14,1420),(15,1680),(16,570),(17,30),(18,39),(20,820),(26,100)]
private def b0wq : List (ℤ × Form) := [(1060,TerminalTransportLossRowTable.r1.form),(104540,TerminalTransportLossRowTable.r2.form),(6240,TerminalTransportLossRowTable.r3.form),(-21360,TerminalTransportLossRowTable.r5.form),(10680,TerminalTransportLossRowTable.r6.form),(820,TerminalTransportLossRowTable.r7.form),(850,TerminalTransportLossRowTable.r8.form),(3060,TerminalTransportLossRowTable.r9.form),(-3320,TerminalTransportLossRowTable.r12.form),(1640,TerminalTransportLossRowTable.r13.form),(1420,TerminalTransportLossRowTable.r14.form),(1680,TerminalTransportLossRowTable.r15.form),(570,TerminalTransportLossRowTable.r16.form),(30,TerminalTransportLossRowTable.r17.form),(39,TerminalTransportLossRowTable.r18.form),(820,TerminalTransportLossRowTable.r20.form),(100,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 6238669081 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,8374),(2,835304),(3,49920),(4,312),(5,-169368),(6,84684),(7,6478),(8,6715),(9,11218),(11,6478),(12,-26228),(13,12956),(14,11218),(15,13272),(16,4503),(17,237),(19,12956),(21,312),(26,790)]
private def b0wq : List (ℤ × Form) := [(8374,TerminalTransportLossRowTable.r1.form),(835304,TerminalTransportLossRowTable.r2.form),(49920,TerminalTransportLossRowTable.r3.form),(312,TerminalTransportLossRowTable.r4.form),(-169368,TerminalTransportLossRowTable.r5.form),(84684,TerminalTransportLossRowTable.r6.form),(6478,TerminalTransportLossRowTable.r7.form),(6715,TerminalTransportLossRowTable.r8.form),(11218,TerminalTransportLossRowTable.r9.form),(6478,TerminalTransportLossRowTable.r11.form),(-26228,TerminalTransportLossRowTable.r12.form),(12956,TerminalTransportLossRowTable.r13.form),(11218,TerminalTransportLossRowTable.r14.form),(13272,TerminalTransportLossRowTable.r15.form),(4503,TerminalTransportLossRowTable.r16.form),(237,TerminalTransportLossRowTable.r17.form),(12956,TerminalTransportLossRowTable.r19.form),(312,TerminalTransportLossRowTable.r21.form),(790,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 49945597084 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,8374),(2,835304),(3,49920),(4,312),(5,-169368),(6,84684),(7,6478),(8,6715),(9,24174),(12,-26228),(13,12956),(14,11218),(15,13272),(16,4503),(17,237),(20,6478),(21,312),(26,790)]
private def b0wq : List (ℤ × Form) := [(8374,TerminalTransportLossRowTable.r1.form),(835304,TerminalTransportLossRowTable.r2.form),(49920,TerminalTransportLossRowTable.r3.form),(312,TerminalTransportLossRowTable.r4.form),(-169368,TerminalTransportLossRowTable.r5.form),(84684,TerminalTransportLossRowTable.r6.form),(6478,TerminalTransportLossRowTable.r7.form),(6715,TerminalTransportLossRowTable.r8.form),(24174,TerminalTransportLossRowTable.r9.form),(-26228,TerminalTransportLossRowTable.r12.form),(12956,TerminalTransportLossRowTable.r13.form),(11218,TerminalTransportLossRowTable.r14.form),(13272,TerminalTransportLossRowTable.r15.form),(4503,TerminalTransportLossRowTable.r16.form),(237,TerminalTransportLossRowTable.r17.form),(6478,TerminalTransportLossRowTable.r20.form),(312,TerminalTransportLossRowTable.r21.form),(790,TerminalTransportLossRowTable.r26.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 49945597084 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,7181420979313022608),(1,303000641944234860),(4,-5379006136100630796),(7,652501854725476859),(8,447128398666513290),(9,669333544853566004),(10,173654771002415180),(11,478847083723061679),(12,-1612614598313226094),(13,957694167446123358),(14,669333544853566004),(15,654920430867102736),(16,222205146187052714),(17,11695007694055406),(19,957694167446123358),(22,1242),(26,67925820813920550),(27,5847863303520)]
private def b0wq : List (ℤ × Form) := [(7181420979313022608,TerminalTransportLossRowTable.r0.form),(303000641944234860,TerminalTransportLossRowTable.r1.form),(-5379006136100630796,TerminalTransportLossRowTable.r4.form),(652501854725476859,TerminalTransportLossRowTable.r7.form),(447128398666513290,TerminalTransportLossRowTable.r8.form),(669333544853566004,TerminalTransportLossRowTable.r9.form),(173654771002415180,TerminalTransportLossRowTable.r10.form),(478847083723061679,TerminalTransportLossRowTable.r11.form),(-1612614598313226094,TerminalTransportLossRowTable.r12.form),(957694167446123358,TerminalTransportLossRowTable.r13.form),(669333544853566004,TerminalTransportLossRowTable.r14.form),(654920430867102736,TerminalTransportLossRowTable.r15.form),(222205146187052714,TerminalTransportLossRowTable.r16.form),(11695007694055406,TerminalTransportLossRowTable.r17.form),(957694167446123358,TerminalTransportLossRowTable.r19.form),(1242,TerminalTransportLossRowTable.r22.form),(67925820813920550,TerminalTransportLossRowTable.r26.form),(5847863303520,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 2455247030461036278173 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,7181420979313022608),(1,303000641944234860),(4,-5379006136100630796),(7,652501854725476859),(8,447128398666513290),(9,1627027712299689362),(10,173654771002415180),(12,-1612614598313226094),(13,957694167446123358),(14,669333544853566004),(15,654920430867102736),(16,222205146187052714),(17,11695007694055406),(20,478847083723061679),(22,1242),(26,67925820813920550),(27,5847863303520)]
private def b0wq : List (ℤ × Form) := [(7181420979313022608,TerminalTransportLossRowTable.r0.form),(303000641944234860,TerminalTransportLossRowTable.r1.form),(-5379006136100630796,TerminalTransportLossRowTable.r4.form),(652501854725476859,TerminalTransportLossRowTable.r7.form),(447128398666513290,TerminalTransportLossRowTable.r8.form),(1627027712299689362,TerminalTransportLossRowTable.r9.form),(173654771002415180,TerminalTransportLossRowTable.r10.form),(-1612614598313226094,TerminalTransportLossRowTable.r12.form),(957694167446123358,TerminalTransportLossRowTable.r13.form),(669333544853566004,TerminalTransportLossRowTable.r14.form),(654920430867102736,TerminalTransportLossRowTable.r15.form),(222205146187052714,TerminalTransportLossRowTable.r16.form),(11695007694055406,TerminalTransportLossRowTable.r17.form),(478847083723061679,TerminalTransportLossRowTable.r20.form),(1242,TerminalTransportLossRowTable.r22.form),(67925820813920550,TerminalTransportLossRowTable.r26.form),(5847863303520,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 2455247030461036278173 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,1196902880736579230),(1,50499168046089864),(4,-896500932136434072),(7,108771848918526703),(8,74523104023921665),(9,111551453730244318),(10,28958084324371300),(11,79813764594155403),(12,-268763717796419678),(13,159627529188310806),(14,111551453730244318),(15,109136188608108872),(16,37028349706322653),(17,1948860510859087),(19,159627529188310806),(23,207),(26,11322549090258840),(27,1884247241760)]
private def b0wq : List (ℤ × Form) := [(1196902880736579230,TerminalTransportLossRowTable.r0.form),(50499168046089864,TerminalTransportLossRowTable.r1.form),(-896500932136434072,TerminalTransportLossRowTable.r4.form),(108771848918526703,TerminalTransportLossRowTable.r7.form),(74523104023921665,TerminalTransportLossRowTable.r8.form),(111551453730244318,TerminalTransportLossRowTable.r9.form),(28958084324371300,TerminalTransportLossRowTable.r10.form),(79813764594155403,TerminalTransportLossRowTable.r11.form),(-268763717796419678,TerminalTransportLossRowTable.r12.form),(159627529188310806,TerminalTransportLossRowTable.r13.form),(111551453730244318,TerminalTransportLossRowTable.r14.form),(109136188608108872,TerminalTransportLossRowTable.r15.form),(37028349706322653,TerminalTransportLossRowTable.r16.form),(1948860510859087,TerminalTransportLossRowTable.r17.form),(159627529188310806,TerminalTransportLossRowTable.r19.form),(207,TerminalTransportLossRowTable.r23.form),(11322549090258840,TerminalTransportLossRowTable.r26.form),(1884247241760,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 415826581893902924233 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,1196902880736579230),(1,50499168046089864),(4,-896500932136434072),(7,108771848918526703),(8,74523104023921665),(9,271178982918555124),(10,28958084324371300),(12,-268763717796419678),(13,159627529188310806),(14,111551453730244318),(15,109136188608108872),(16,37028349706322653),(17,1948860510859087),(20,79813764594155403),(23,207),(26,11322549090258840),(27,1884247241760)]
private def b0wq : List (ℤ × Form) := [(1196902880736579230,TerminalTransportLossRowTable.r0.form),(50499168046089864,TerminalTransportLossRowTable.r1.form),(-896500932136434072,TerminalTransportLossRowTable.r4.form),(108771848918526703,TerminalTransportLossRowTable.r7.form),(74523104023921665,TerminalTransportLossRowTable.r8.form),(271178982918555124,TerminalTransportLossRowTable.r9.form),(28958084324371300,TerminalTransportLossRowTable.r10.form),(-268763717796419678,TerminalTransportLossRowTable.r12.form),(159627529188310806,TerminalTransportLossRowTable.r13.form),(111551453730244318,TerminalTransportLossRowTable.r14.form),(109136188608108872,TerminalTransportLossRowTable.r15.form),(37028349706322653,TerminalTransportLossRowTable.r16.form),(1948860510859087,TerminalTransportLossRowTable.r17.form),(79813764594155403,TerminalTransportLossRowTable.r20.form),(207,TerminalTransportLossRowTable.r23.form),(11322549090258840,TerminalTransportLossRowTable.r26.form),(1884247241760,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 415826581893902924233 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,4787613983814872636),(1,202000427861827938),(4,-3586004088940743876),(7,435001236266147074),(8,298085598961965195),(9,446222363012598994),(10,115769847277056400),(11,319231388989090674),(12,-1075076398337944124),(13,638462777978181348),(14,446222363012598994),(15,436613620359762776),(16,148136764050633799),(17,7796671792138621),(19,638462777978181348),(24,414),(26,45283880519971470),(27,3898575535680)]
private def b0wq : List (ℤ × Form) := [(4787613983814872636,TerminalTransportLossRowTable.r0.form),(202000427861827938,TerminalTransportLossRowTable.r1.form),(-3586004088940743876,TerminalTransportLossRowTable.r4.form),(435001236266147074,TerminalTransportLossRowTable.r7.form),(298085598961965195,TerminalTransportLossRowTable.r8.form),(446222363012598994,TerminalTransportLossRowTable.r9.form),(115769847277056400,TerminalTransportLossRowTable.r10.form),(319231388989090674,TerminalTransportLossRowTable.r11.form),(-1075076398337944124,TerminalTransportLossRowTable.r12.form),(638462777978181348,TerminalTransportLossRowTable.r13.form),(446222363012598994,TerminalTransportLossRowTable.r14.form),(436613620359762776,TerminalTransportLossRowTable.r15.form),(148136764050633799,TerminalTransportLossRowTable.r16.form),(7796671792138621,TerminalTransportLossRowTable.r17.form),(638462777978181348,TerminalTransportLossRowTable.r19.form),(414,TerminalTransportLossRowTable.r24.form),(45283880519971470,TerminalTransportLossRowTable.r26.form),(3898575535680,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 1636831352796478966312 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,4787613983814872636),(1,202000427861827938),(4,-3586004088940743876),(7,435001236266147074),(8,298085598961965195),(9,1084685140990780342),(10,115769847277056400),(12,-1075076398337944124),(13,638462777978181348),(14,446222363012598994),(15,436613620359762776),(16,148136764050633799),(17,7796671792138621),(20,319231388989090674),(24,414),(26,45283880519971470),(27,3898575535680)]
private def b0wq : List (ℤ × Form) := [(4787613983814872636,TerminalTransportLossRowTable.r0.form),(202000427861827938,TerminalTransportLossRowTable.r1.form),(-3586004088940743876,TerminalTransportLossRowTable.r4.form),(435001236266147074,TerminalTransportLossRowTable.r7.form),(298085598961965195,TerminalTransportLossRowTable.r8.form),(1084685140990780342,TerminalTransportLossRowTable.r9.form),(115769847277056400,TerminalTransportLossRowTable.r10.form),(-1075076398337944124,TerminalTransportLossRowTable.r12.form),(638462777978181348,TerminalTransportLossRowTable.r13.form),(446222363012598994,TerminalTransportLossRowTable.r14.form),(436613620359762776,TerminalTransportLossRowTable.r15.form),(148136764050633799,TerminalTransportLossRowTable.r16.form),(7796671792138621,TerminalTransportLossRowTable.r17.form),(319231388989090674,TerminalTransportLossRowTable.r20.form),(414,TerminalTransportLossRowTable.r24.form),(45283880519971470,TerminalTransportLossRowTable.r26.form),(3898575535680,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 1636831352796478966312 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,14362834561657523452),(1,605990016250092462),(4,-10758011180258178900),(7,1305262186369807940),(8,894277247839928985),(9,1338617444093596790),(10,347497011718794440),(11,957765174651013500),(12,-3225164611944416320),(13,1915530349302027000),(14,1338617444093596790),(15,1309634262642389320),(16,444340196253667805),(17,23386326118614095),(19,1915530349302027000),(25,1242),(26,135870589015179390),(27,22610966901120)]
private def b0wq : List (ℤ × Form) := [(14362834561657523452,TerminalTransportLossRowTable.r0.form),(605990016250092462,TerminalTransportLossRowTable.r1.form),(-10758011180258178900,TerminalTransportLossRowTable.r4.form),(1305262186369807940,TerminalTransportLossRowTable.r7.form),(894277247839928985,TerminalTransportLossRowTable.r8.form),(1338617444093596790,TerminalTransportLossRowTable.r9.form),(347497011718794440,TerminalTransportLossRowTable.r10.form),(957765174651013500,TerminalTransportLossRowTable.r11.form),(-3225164611944416320,TerminalTransportLossRowTable.r12.form),(1915530349302027000,TerminalTransportLossRowTable.r13.form),(1338617444093596790,TerminalTransportLossRowTable.r14.form),(1309634262642389320,TerminalTransportLossRowTable.r15.form),(444340196253667805,TerminalTransportLossRowTable.r16.form),(23386326118614095,TerminalTransportLossRowTable.r17.form),(1915530349302027000,TerminalTransportLossRowTable.r19.form),(1242,TerminalTransportLossRowTable.r25.form),(135870589015179390,TerminalTransportLossRowTable.r26.form),(22610966901120,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 4989918980194199433386 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,14362834561657523452),(1,605990016250092462),(4,-10758011180258178900),(7,1305262186369807940),(8,894277247839928985),(9,3254147793395623790),(10,347497011718794440),(12,-3225164611944416320),(13,1915530349302027000),(14,1338617444093596790),(15,1309634262642389320),(16,444340196253667805),(17,23386326118614095),(20,957765174651013500),(25,1242),(26,135870589015179390),(27,22610966901120)]
private def b0wq : List (ℤ × Form) := [(14362834561657523452,TerminalTransportLossRowTable.r0.form),(605990016250092462,TerminalTransportLossRowTable.r1.form),(-10758011180258178900,TerminalTransportLossRowTable.r4.form),(1305262186369807940,TerminalTransportLossRowTable.r7.form),(894277247839928985,TerminalTransportLossRowTable.r8.form),(3254147793395623790,TerminalTransportLossRowTable.r9.form),(347497011718794440,TerminalTransportLossRowTable.r10.form),(-3225164611944416320,TerminalTransportLossRowTable.r12.form),(1915530349302027000,TerminalTransportLossRowTable.r13.form),(1338617444093596790,TerminalTransportLossRowTable.r14.form),(1309634262642389320,TerminalTransportLossRowTable.r15.form),(444340196253667805,TerminalTransportLossRowTable.r16.form),(23386326118614095,TerminalTransportLossRowTable.r17.form),(957765174651013500,TerminalTransportLossRowTable.r20.form),(1242,TerminalTransportLossRowTable.r25.form),(135870589015179390,TerminalTransportLossRowTable.r26.form),(22610966901120,TerminalTransportLossRowTable.r27.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 4989918980194199433386 x hx h (by decide)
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (40659 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433533 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((210447319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate21 (x : ℕ → ℚ) : Prop := (((215690194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLoss.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(23888263069523649583652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLoss.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23888229571294894695738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLoss.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(47776526115158992525270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLoss.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47776459118701482749442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate18 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
  · exact e26
  · exact e27
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate18 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx h
  · exact e26
  · exact e27
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate21 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx p
  · exact e26
  · exact e27
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate21 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx p
  · exact e26
  · exact e27
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate22 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx p
  · exact e26
  · exact e27
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
  · exact e26
  · exact e27
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate23 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate23 x hx p
  · exact e26
  · exact e27
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
  · exact e26
  · exact e27
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate24 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate24 x hx p
  · exact e26
  · exact e27
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
  · exact e26
  · exact e27
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate25 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate25 x hx p
  · exact e26
  · exact e27
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i) (e26 : BetaKernel.terminalTransportLoss.Holds x 26) (e27 : BetaKernel.terminalTransportLoss.Holds x 27)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
  · exact e26
  · exact e27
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
  · exact exclude_case0 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case1 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case2 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case3 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case4 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case5 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case6 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case7 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case8 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case9 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case10 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
  · exact exclude_case11 x hx rows (predicate26 x hx source.row26) (predicate27 x hx source.row27) p h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss

end Merged_BetaKernelTerminalTransportLossRows
