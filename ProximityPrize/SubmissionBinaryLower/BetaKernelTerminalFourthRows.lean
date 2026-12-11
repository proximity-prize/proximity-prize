import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalFourth
section Merged_BetaKernelTerminalFourth
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalFourthRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-44420) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433533) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 6291456 (n 0 (n (-32) (n 0 (n (-2) z z) z) (n (-4) (n (-3) z z) z)) (n 4 (n 0 (n (-5) z z) z) (n 4 z z))) (n 0 z (n 20 (n (-7) (n 2 z z) z) (n (-2) z z)))), .le⟩
def r19 : Row := ⟨(n 210447319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 215690194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r23 : Row := ⟨(n (-23888263069523649583652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r24 : Row := ⟨(n (-23888229571294894695738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r25 : Row := ⟨(n (-47776526115158992525270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r26 : Row := ⟨(n (-47776459118701482749442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
end TerminalFourthRowTable
namespace terminalFourth
open TerminalFourthRowTable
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
private def b0w : Weights := [(1,320),(2,18540),(4,1120),(6,-1120),(7,1840),(8,160),(9,80),(10,200),(11,80),(12,80),(13,-480),(14,240),(15,200),(16,320),(17,120),(18,80),(19,7),(20,160)]
private def b0wq : List (ℤ × Form) := [(320,TerminalFourthRowTable.r1.form),(18540,TerminalFourthRowTable.r2.form),(1120,TerminalFourthRowTable.r4.form),(-1120,TerminalFourthRowTable.r6.form),(1840,TerminalFourthRowTable.r7.form),(160,TerminalFourthRowTable.r8.form),(80,TerminalFourthRowTable.r9.form),(200,TerminalFourthRowTable.r10.form),(80,TerminalFourthRowTable.r11.form),(80,TerminalFourthRowTable.r12.form),(-480,TerminalFourthRowTable.r13.form),(240,TerminalFourthRowTable.r14.form),(200,TerminalFourthRowTable.r15.form),(320,TerminalFourthRowTable.r16.form),(120,TerminalFourthRowTable.r17.form),(80,TerminalFourthRowTable.r18.form),(7,TerminalFourthRowTable.r19.form),(160,TerminalFourthRowTable.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1129001353 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,320),(2,18540),(4,1120),(6,-1120),(7,1840),(8,160),(9,80),(10,360),(11,80),(13,-480),(14,240),(15,200),(16,320),(17,120),(18,80),(19,7),(21,80)]
private def b0wq : List (ℤ × Form) := [(320,TerminalFourthRowTable.r1.form),(18540,TerminalFourthRowTable.r2.form),(1120,TerminalFourthRowTable.r4.form),(-1120,TerminalFourthRowTable.r6.form),(1840,TerminalFourthRowTable.r7.form),(160,TerminalFourthRowTable.r8.form),(80,TerminalFourthRowTable.r9.form),(360,TerminalFourthRowTable.r10.form),(80,TerminalFourthRowTable.r11.form),(-480,TerminalFourthRowTable.r13.form),(240,TerminalFourthRowTable.r14.form),(200,TerminalFourthRowTable.r15.form),(320,TerminalFourthRowTable.r16.form),(120,TerminalFourthRowTable.r17.form),(80,TerminalFourthRowTable.r18.form),(7,TerminalFourthRowTable.r19.form),(80,TerminalFourthRowTable.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1129001353 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,632),(2,37040),(4,2240),(5,14),(6,-2240),(7,3648),(8,316),(9,158),(10,395),(11,158),(12,158),(13,-948),(14,474),(15,395),(16,632),(17,237),(18,158),(20,316),(22,14)]
private def b0wq : List (ℤ × Form) := [(632,TerminalFourthRowTable.r1.form),(37040,TerminalFourthRowTable.r2.form),(2240,TerminalFourthRowTable.r4.form),(14,TerminalFourthRowTable.r5.form),(-2240,TerminalFourthRowTable.r6.form),(3648,TerminalFourthRowTable.r7.form),(316,TerminalFourthRowTable.r8.form),(158,TerminalFourthRowTable.r9.form),(395,TerminalFourthRowTable.r10.form),(158,TerminalFourthRowTable.r11.form),(158,TerminalFourthRowTable.r12.form),(-948,TerminalFourthRowTable.r13.form),(474,TerminalFourthRowTable.r14.form),(395,TerminalFourthRowTable.r15.form),(632,TerminalFourthRowTable.r16.form),(237,TerminalFourthRowTable.r17.form),(158,TerminalFourthRowTable.r18.form),(316,TerminalFourthRowTable.r20.form),(14,TerminalFourthRowTable.r22.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 2259292745 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,632),(2,37040),(4,2240),(5,14),(6,-2240),(7,3648),(8,316),(9,158),(10,711),(11,158),(13,-948),(14,474),(15,395),(16,632),(17,237),(18,158),(21,158),(22,14)]
private def b0wq : List (ℤ × Form) := [(632,TerminalFourthRowTable.r1.form),(37040,TerminalFourthRowTable.r2.form),(2240,TerminalFourthRowTable.r4.form),(14,TerminalFourthRowTable.r5.form),(-2240,TerminalFourthRowTable.r6.form),(3648,TerminalFourthRowTable.r7.form),(316,TerminalFourthRowTable.r8.form),(158,TerminalFourthRowTable.r9.form),(711,TerminalFourthRowTable.r10.form),(158,TerminalFourthRowTable.r11.form),(-948,TerminalFourthRowTable.r13.form),(474,TerminalFourthRowTable.r14.form),(395,TerminalFourthRowTable.r15.form),(632,TerminalFourthRowTable.r16.form),(237,TerminalFourthRowTable.r17.form),(158,TerminalFourthRowTable.r18.form),(158,TerminalFourthRowTable.r21.form),(14,TerminalFourthRowTable.r22.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 2259292745 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,407134330166727276),(1,47582415618050172),(3,663595991968558),(4,663271110673918),(5,-298833674227812822),(6,415768590230000448),(8,25985536889375028),(9,12992768444687514),(10,32481921111718785),(11,12992768444687514),(12,12992768444687514),(13,-77956610668125084),(14,38978305334062542),(15,32481921111718785),(16,51971073778750056),(17,19489152667031271),(18,12992768444687514),(20,25985536889375028),(23,69)]
private def b0wq : List (ℤ × Form) := [(407134330166727276,TerminalFourthRowTable.r0.form),(47582415618050172,TerminalFourthRowTable.r1.form),(663595991968558,TerminalFourthRowTable.r3.form),(663271110673918,TerminalFourthRowTable.r4.form),(-298833674227812822,TerminalFourthRowTable.r5.form),(415768590230000448,TerminalFourthRowTable.r6.form),(25985536889375028,TerminalFourthRowTable.r8.form),(12992768444687514,TerminalFourthRowTable.r9.form),(32481921111718785,TerminalFourthRowTable.r10.form),(12992768444687514,TerminalFourthRowTable.r11.form),(12992768444687514,TerminalFourthRowTable.r12.form),(-77956610668125084,TerminalFourthRowTable.r13.form),(38978305334062542,TerminalFourthRowTable.r14.form),(32481921111718785,TerminalFourthRowTable.r15.form),(51971073778750056,TerminalFourthRowTable.r16.form),(19489152667031271,TerminalFourthRowTable.r17.form),(12992768444687514,TerminalFourthRowTable.r18.form),(25985536889375028,TerminalFourthRowTable.r20.form),(69,TerminalFourthRowTable.r23.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 171890691264351608347 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,407134330166727276),(1,47582415618050172),(3,663595991968558),(4,663271110673918),(5,-298833674227812822),(6,415768590230000448),(8,25985536889375028),(9,12992768444687514),(10,58467458001093813),(11,12992768444687514),(13,-77956610668125084),(14,38978305334062542),(15,32481921111718785),(16,51971073778750056),(17,19489152667031271),(18,12992768444687514),(21,12992768444687514),(23,69)]
private def b0wq : List (ℤ × Form) := [(407134330166727276,TerminalFourthRowTable.r0.form),(47582415618050172,TerminalFourthRowTable.r1.form),(663595991968558,TerminalFourthRowTable.r3.form),(663271110673918,TerminalFourthRowTable.r4.form),(-298833674227812822,TerminalFourthRowTable.r5.form),(415768590230000448,TerminalFourthRowTable.r6.form),(25985536889375028,TerminalFourthRowTable.r8.form),(12992768444687514,TerminalFourthRowTable.r9.form),(58467458001093813,TerminalFourthRowTable.r10.form),(12992768444687514,TerminalFourthRowTable.r11.form),(-77956610668125084,TerminalFourthRowTable.r13.form),(38978305334062542,TerminalFourthRowTable.r14.form),(32481921111718785,TerminalFourthRowTable.r15.form),(51971073778750056,TerminalFourthRowTable.r16.form),(19489152667031271,TerminalFourthRowTable.r17.form),(12992768444687514,TerminalFourthRowTable.r18.form),(12992768444687514,TerminalFourthRowTable.r21.form),(69,TerminalFourthRowTable.r23.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 171890691264351608347 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,407134592247237210),(1,47582714013410682),(3,659861097802196),(4,659233015388276),(5,-298833644045478024),(6,415768548237186816),(8,25985534264824176),(9,12992767132412088),(10,32481917831030220),(11,12992767132412088),(12,12992767132412088),(13,-77956602794472528),(14,38978301397236264),(15,32481917831030220),(16,51971068529648352),(17,19489150698618132),(18,12992767132412088),(20,25985534264824176),(24,69)]
private def b0wq : List (ℤ × Form) := [(407134592247237210,TerminalFourthRowTable.r0.form),(47582714013410682,TerminalFourthRowTable.r1.form),(659861097802196,TerminalFourthRowTable.r3.form),(659233015388276,TerminalFourthRowTable.r4.form),(-298833644045478024,TerminalFourthRowTable.r5.form),(415768548237186816,TerminalFourthRowTable.r6.form),(25985534264824176,TerminalFourthRowTable.r8.form),(12992767132412088,TerminalFourthRowTable.r9.form),(32481917831030220,TerminalFourthRowTable.r10.form),(12992767132412088,TerminalFourthRowTable.r11.form),(12992767132412088,TerminalFourthRowTable.r12.form),(-77956602794472528,TerminalFourthRowTable.r13.form),(38978301397236264,TerminalFourthRowTable.r14.form),(32481917831030220,TerminalFourthRowTable.r15.form),(51971068529648352,TerminalFourthRowTable.r16.form),(19489150698618132,TerminalFourthRowTable.r17.form),(12992767132412088,TerminalFourthRowTable.r18.form),(25985534264824176,TerminalFourthRowTable.r20.form),(69,TerminalFourthRowTable.r24.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 174214942861472414498 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,407134592247237210),(1,47582714013410682),(3,659861097802196),(4,659233015388276),(5,-298833644045478024),(6,415768548237186816),(8,25985534264824176),(9,12992767132412088),(10,58467452095854396),(11,12992767132412088),(13,-77956602794472528),(14,38978301397236264),(15,32481917831030220),(16,51971068529648352),(17,19489150698618132),(18,12992767132412088),(21,12992767132412088),(24,69)]
private def b0wq : List (ℤ × Form) := [(407134592247237210,TerminalFourthRowTable.r0.form),(47582714013410682,TerminalFourthRowTable.r1.form),(659861097802196,TerminalFourthRowTable.r3.form),(659233015388276,TerminalFourthRowTable.r4.form),(-298833644045478024,TerminalFourthRowTable.r5.form),(415768548237186816,TerminalFourthRowTable.r6.form),(25985534264824176,TerminalFourthRowTable.r8.form),(12992767132412088,TerminalFourthRowTable.r9.form),(58467452095854396,TerminalFourthRowTable.r10.form),(12992767132412088,TerminalFourthRowTable.r11.form),(-77956602794472528,TerminalFourthRowTable.r13.form),(38978301397236264,TerminalFourthRowTable.r14.form),(32481917831030220,TerminalFourthRowTable.r15.form),(51971068529648352,TerminalFourthRowTable.r16.form),(19489150698618132,TerminalFourthRowTable.r17.form),(12992767132412088,TerminalFourthRowTable.r18.form),(12992767132412088,TerminalFourthRowTable.r21.form),(69,TerminalFourthRowTable.r24.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 174214942861472414498 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,271422886642106602),(1,31721610396172858),(3,442397327758028),(4,442180740228268),(5,-199222449385596882),(6,277179060014743488),(8,17323691250921468),(9,8661845625460734),(10,21654614063651835),(11,8661845625460734),(12,8661845625460734),(13,-51971073752764404),(14,25985536876382202),(15,21654614063651835),(16,34647382501842936),(17,12992768438191101),(18,8661845625460734),(20,17323691250921468),(25,23)]
private def b0wq : List (ℤ × Form) := [(271422886642106602,TerminalFourthRowTable.r0.form),(31721610396172858,TerminalFourthRowTable.r1.form),(442397327758028,TerminalFourthRowTable.r3.form),(442180740228268,TerminalFourthRowTable.r4.form),(-199222449385596882,TerminalFourthRowTable.r5.form),(277179060014743488,TerminalFourthRowTable.r6.form),(17323691250921468,TerminalFourthRowTable.r8.form),(8661845625460734,TerminalFourthRowTable.r9.form),(21654614063651835,TerminalFourthRowTable.r10.form),(8661845625460734,TerminalFourthRowTable.r11.form),(8661845625460734,TerminalFourthRowTable.r12.form),(-51971073752764404,TerminalFourthRowTable.r13.form),(25985536876382202,TerminalFourthRowTable.r14.form),(21654614063651835,TerminalFourthRowTable.r15.form),(34647382501842936,TerminalFourthRowTable.r16.form),(12992768438191101,TerminalFourthRowTable.r17.form),(8661845625460734,TerminalFourthRowTable.r18.form),(17323691250921468,TerminalFourthRowTable.r20.form),(23,TerminalFourthRowTable.r25.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 114593794117501975475 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,271422886642106602),(1,31721610396172858),(3,442397327758028),(4,442180740228268),(5,-199222449385596882),(6,277179060014743488),(8,17323691250921468),(9,8661845625460734),(10,38978305314573303),(11,8661845625460734),(13,-51971073752764404),(14,25985536876382202),(15,21654614063651835),(16,34647382501842936),(17,12992768438191101),(18,8661845625460734),(21,8661845625460734),(25,23)]
private def b0wq : List (ℤ × Form) := [(271422886642106602,TerminalFourthRowTable.r0.form),(31721610396172858,TerminalFourthRowTable.r1.form),(442397327758028,TerminalFourthRowTable.r3.form),(442180740228268,TerminalFourthRowTable.r4.form),(-199222449385596882,TerminalFourthRowTable.r5.form),(277179060014743488,TerminalFourthRowTable.r6.form),(17323691250921468,TerminalFourthRowTable.r8.form),(8661845625460734,TerminalFourthRowTable.r9.form),(38978305314573303,TerminalFourthRowTable.r10.form),(8661845625460734,TerminalFourthRowTable.r11.form),(-51971073752764404,TerminalFourthRowTable.r13.form),(25985536876382202,TerminalFourthRowTable.r14.form),(21654614063651835,TerminalFourthRowTable.r15.form),(34647382501842936,TerminalFourthRowTable.r16.form),(12992768438191101,TerminalFourthRowTable.r17.form),(8661845625460734,TerminalFourthRowTable.r18.form),(8661845625460734,TerminalFourthRowTable.r21.form),(23,TerminalFourthRowTable.r25.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 114593794117501975475 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,814269184087339674),(1,95165427979239594),(3,1319722194941360),(4,1318466030113520),(5,-597667287792121050),(6,831537096058603200),(8,51971068503662700),(9,25985534251831350),(10,64963835629578375),(11,25985534251831350),(12,25985534251831350),(13,-155913205510988100),(14,77956602755494050),(15,64963835629578375),(16,103942137007325400),(17,38978301377747025),(18,25985534251831350),(20,51971068503662700),(26,69)]
private def b0wq : List (ℤ × Form) := [(814269184087339674,TerminalFourthRowTable.r0.form),(95165427979239594,TerminalFourthRowTable.r1.form),(1319722194941360,TerminalFourthRowTable.r3.form),(1318466030113520,TerminalFourthRowTable.r4.form),(-597667287792121050,TerminalFourthRowTable.r5.form),(831537096058603200,TerminalFourthRowTable.r6.form),(51971068503662700,TerminalFourthRowTable.r8.form),(25985534251831350,TerminalFourthRowTable.r9.form),(64963835629578375,TerminalFourthRowTable.r10.form),(25985534251831350,TerminalFourthRowTable.r11.form),(25985534251831350,TerminalFourthRowTable.r12.form),(-155913205510988100,TerminalFourthRowTable.r13.form),(77956602755494050,TerminalFourthRowTable.r14.form),(64963835629578375,TerminalFourthRowTable.r15.form),(103942137007325400,TerminalFourthRowTable.r16.form),(38978301377747025,TerminalFourthRowTable.r17.form),(25985534251831350,TerminalFourthRowTable.r18.form),(51971068503662700,TerminalFourthRowTable.r20.form),(69,TerminalFourthRowTable.r26.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 348429885546747538727 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,814269184087339674),(1,95165427979239594),(3,1319722194941360),(4,1318466030113520),(5,-597667287792121050),(6,831537096058603200),(8,51971068503662700),(9,25985534251831350),(10,116934904133241075),(11,25985534251831350),(13,-155913205510988100),(14,77956602755494050),(15,64963835629578375),(16,103942137007325400),(17,38978301377747025),(18,25985534251831350),(21,25985534251831350),(26,69)]
private def b0wq : List (ℤ × Form) := [(814269184087339674,TerminalFourthRowTable.r0.form),(95165427979239594,TerminalFourthRowTable.r1.form),(1319722194941360,TerminalFourthRowTable.r3.form),(1318466030113520,TerminalFourthRowTable.r4.form),(-597667287792121050,TerminalFourthRowTable.r5.form),(831537096058603200,TerminalFourthRowTable.r6.form),(51971068503662700,TerminalFourthRowTable.r8.form),(25985534251831350,TerminalFourthRowTable.r9.form),(116934904133241075,TerminalFourthRowTable.r10.form),(25985534251831350,TerminalFourthRowTable.r11.form),(-155913205510988100,TerminalFourthRowTable.r13.form),(77956602755494050,TerminalFourthRowTable.r14.form),(64963835629578375,TerminalFourthRowTable.r15.form),(103942137007325400,TerminalFourthRowTable.r16.form),(38978301377747025,TerminalFourthRowTable.r17.form),(25985534251831350,TerminalFourthRowTable.r18.form),(25985534251831350,TerminalFourthRowTable.r21.form),(69,TerminalFourthRowTable.r26.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 348429885546747538727 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
end terminalFourth
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalFourth

-- merged module BetaKernelTerminalFourthRows
section Merged_BetaKernelTerminalFourthRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalFourth
open TerminalFourthRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalFourth.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalFourth.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalFourth.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalFourth.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (44420 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalFourth.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalFourth.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalFourth.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433533 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalFourth.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalFourth.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalFourth.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalFourth.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalFourth.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalFourth.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalFourth.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalFourth.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalFourth.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalFourth.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalFourth.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((6291456 : ℚ) + ((-(32 : ℚ)) * (x 3)) + ((4 : ℚ) * (x 5)) + ((20 : ℚ) * (x 6)) + ((-(7 : ℚ)) * (x 10)) + ((-(4 : ℚ)) * (x 11)) + ((4 : ℚ) * (x 13)) + ((-(2 : ℚ)) * (x 14)) + ((-(2 : ℚ)) * (x 15)) + ((-(5 : ℚ)) * (x 17)) + ((2 : ℚ) * (x 18)) + ((-(3 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((210447319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalFourth.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalFourth.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalFourth.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((215690194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23888263069523649583652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(23888229571294894695738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47776526115158992525270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(47776459118701482749442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalFourth.Holds x 26 := by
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
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalFourth.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalFourth.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalFourth.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalFourth.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalFourth.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalFourth

end Merged_BetaKernelTerminalFourthRows
