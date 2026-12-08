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
def r3 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r19 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r20 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r21 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r22 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r23 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r24 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r25 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
end TerminalTransportLossRowTable
namespace terminalTransportLoss
open TerminalTransportLossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 18) || [18,19].contains i
def active1 (i : ℕ) : Bool := (i < 18) || [18,20].contains i
def active2 (i : ℕ) : Bool := (i < 18) || [19,21].contains i
def active3 (i : ℕ) : Bool := (i < 18) || [20,21].contains i
def active4 (i : ℕ) : Bool := (i < 18) || [19,22].contains i
def active5 (i : ℕ) : Bool := (i < 18) || [20,22].contains i
def active6 (i : ℕ) : Bool := (i < 18) || [19,23].contains i
def active7 (i : ℕ) : Bool := (i < 18) || [20,23].contains i
def active8 (i : ℕ) : Bool := (i < 18) || [19,24].contains i
def active9 (i : ℕ) : Bool := (i < 18) || [20,24].contains i
def active10 (i : ℕ) : Bool := (i < 18) || [19,25].contains i
def active11 (i : ℕ) : Bool := (i < 18) || [20,25].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 18
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,520),(2,9060),(3,520),(5,-2160),(6,1080),(7,145),(8,35),(9,90),(10,60),(11,85),(12,-450),(13,170),(14,90),(15,280),(16,55),(17,5),(18,3),(19,170)]
private def b0wq : List (ℤ × Form) := [(520,TerminalTransportLossRowTable.r1.form),(9060,TerminalTransportLossRowTable.r2.form),(520,TerminalTransportLossRowTable.r3.form),(-2160,TerminalTransportLossRowTable.r5.form),(1080,TerminalTransportLossRowTable.r6.form),(145,TerminalTransportLossRowTable.r7.form),(35,TerminalTransportLossRowTable.r8.form),(90,TerminalTransportLossRowTable.r9.form),(60,TerminalTransportLossRowTable.r10.form),(85,TerminalTransportLossRowTable.r11.form),(-450,TerminalTransportLossRowTable.r12.form),(170,TerminalTransportLossRowTable.r13.form),(90,TerminalTransportLossRowTable.r14.form),(280,TerminalTransportLossRowTable.r15.form),(55,TerminalTransportLossRowTable.r16.form),(5,TerminalTransportLossRowTable.r17.form),(3,TerminalTransportLossRowTable.r18.form),(170,TerminalTransportLossRowTable.r19.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 442208662 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,520),(2,9060),(3,520),(5,-2160),(6,1080),(7,145),(8,35),(9,260),(10,60),(12,-450),(13,170),(14,90),(15,280),(16,55),(17,5),(18,3),(20,85)]
private def b0wq : List (ℤ × Form) := [(520,TerminalTransportLossRowTable.r1.form),(9060,TerminalTransportLossRowTable.r2.form),(520,TerminalTransportLossRowTable.r3.form),(-2160,TerminalTransportLossRowTable.r5.form),(1080,TerminalTransportLossRowTable.r6.form),(145,TerminalTransportLossRowTable.r7.form),(35,TerminalTransportLossRowTable.r8.form),(260,TerminalTransportLossRowTable.r9.form),(60,TerminalTransportLossRowTable.r10.form),(-450,TerminalTransportLossRowTable.r12.form),(170,TerminalTransportLossRowTable.r13.form),(90,TerminalTransportLossRowTable.r14.form),(280,TerminalTransportLossRowTable.r15.form),(55,TerminalTransportLossRowTable.r16.form),(5,TerminalTransportLossRowTable.r17.form),(3,TerminalTransportLossRowTable.r18.form),(85,TerminalTransportLossRowTable.r20.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 442208662 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,8216),(2,144600),(3,8312),(4,48),(5,-34224),(6,17112),(7,2291),(8,553),(9,1422),(10,948),(11,1343),(12,-7110),(13,2686),(14,1422),(15,4424),(16,869),(17,79),(19,2686),(21,48)]
private def b0wq : List (ℤ × Form) := [(8216,TerminalTransportLossRowTable.r1.form),(144600,TerminalTransportLossRowTable.r2.form),(8312,TerminalTransportLossRowTable.r3.form),(48,TerminalTransportLossRowTable.r4.form),(-34224,TerminalTransportLossRowTable.r5.form),(17112,TerminalTransportLossRowTable.r6.form),(2291,TerminalTransportLossRowTable.r7.form),(553,TerminalTransportLossRowTable.r8.form),(1422,TerminalTransportLossRowTable.r9.form),(948,TerminalTransportLossRowTable.r10.form),(1343,TerminalTransportLossRowTable.r11.form),(-7110,TerminalTransportLossRowTable.r12.form),(2686,TerminalTransportLossRowTable.r13.form),(1422,TerminalTransportLossRowTable.r14.form),(4424,TerminalTransportLossRowTable.r15.form),(869,TerminalTransportLossRowTable.r16.form),(79,TerminalTransportLossRowTable.r17.form),(2686,TerminalTransportLossRowTable.r19.form),(48,TerminalTransportLossRowTable.r21.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 7089755843 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,8216),(2,144600),(3,8312),(4,48),(5,-34224),(6,17112),(7,2291),(8,553),(9,4108),(10,948),(12,-7110),(13,2686),(14,1422),(15,4424),(16,869),(17,79),(20,1343),(21,48)]
private def b0wq : List (ℤ × Form) := [(8216,TerminalTransportLossRowTable.r1.form),(144600,TerminalTransportLossRowTable.r2.form),(8312,TerminalTransportLossRowTable.r3.form),(48,TerminalTransportLossRowTable.r4.form),(-34224,TerminalTransportLossRowTable.r5.form),(17112,TerminalTransportLossRowTable.r6.form),(2291,TerminalTransportLossRowTable.r7.form),(553,TerminalTransportLossRowTable.r8.form),(4108,TerminalTransportLossRowTable.r9.form),(948,TerminalTransportLossRowTable.r10.form),(-7110,TerminalTransportLossRowTable.r12.form),(2686,TerminalTransportLossRowTable.r13.form),(1422,TerminalTransportLossRowTable.r14.form),(4424,TerminalTransportLossRowTable.r15.form),(869,TerminalTransportLossRowTable.r16.form),(79,TerminalTransportLossRowTable.r17.form),(1343,TerminalTransportLossRowTable.r20.form),(48,TerminalTransportLossRowTable.r21.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 7089755843 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,560426929457594784),(1,141511977580553240),(2,369719948102658912),(3,17323182749730872),(4,-467739664008750504),(7,62798380815989651),(8,15158229852135433),(9,38978305334062542),(10,25985536889375028),(11,36812843926614623),(12,-194891526670312710),(13,73625687853229246),(14,38978305334062542),(15,121265838817083464),(16,23820075481927109),(17,2165461407447919),(19,73625687853229246),(22,108)]
private def b0wq : List (ℤ × Form) := [(560426929457594784,TerminalTransportLossRowTable.r0.form),(141511977580553240,TerminalTransportLossRowTable.r1.form),(369719948102658912,TerminalTransportLossRowTable.r2.form),(17323182749730872,TerminalTransportLossRowTable.r3.form),(-467739664008750504,TerminalTransportLossRowTable.r4.form),(62798380815989651,TerminalTransportLossRowTable.r7.form),(15158229852135433,TerminalTransportLossRowTable.r8.form),(38978305334062542,TerminalTransportLossRowTable.r9.form),(25985536889375028,TerminalTransportLossRowTable.r10.form),(36812843926614623,TerminalTransportLossRowTable.r11.form),(-194891526670312710,TerminalTransportLossRowTable.r12.form),(73625687853229246,TerminalTransportLossRowTable.r13.form),(38978305334062542,TerminalTransportLossRowTable.r14.form),(121265838817083464,TerminalTransportLossRowTable.r15.form),(23820075481927109,TerminalTransportLossRowTable.r16.form),(2165461407447919,TerminalTransportLossRowTable.r17.form),(73625687853229246,TerminalTransportLossRowTable.r19.form),(108,TerminalTransportLossRowTable.r22.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 67850471128984114451 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,560426929457594784),(1,141511977580553240),(2,369719948102658912),(3,17323182749730872),(4,-467739664008750504),(7,62798380815989651),(8,15158229852135433),(9,112603993187291788),(10,25985536889375028),(12,-194891526670312710),(13,73625687853229246),(14,38978305334062542),(15,121265838817083464),(16,23820075481927109),(17,2165461407447919),(20,36812843926614623),(22,108)]
private def b0wq : List (ℤ × Form) := [(560426929457594784,TerminalTransportLossRowTable.r0.form),(141511977580553240,TerminalTransportLossRowTable.r1.form),(369719948102658912,TerminalTransportLossRowTable.r2.form),(17323182749730872,TerminalTransportLossRowTable.r3.form),(-467739664008750504,TerminalTransportLossRowTable.r4.form),(62798380815989651,TerminalTransportLossRowTable.r7.form),(15158229852135433,TerminalTransportLossRowTable.r8.form),(112603993187291788,TerminalTransportLossRowTable.r9.form),(25985536889375028,TerminalTransportLossRowTable.r10.form),(-194891526670312710,TerminalTransportLossRowTable.r12.form),(73625687853229246,TerminalTransportLossRowTable.r13.form),(38978305334062542,TerminalTransportLossRowTable.r14.form),(121265838817083464,TerminalTransportLossRowTable.r15.form),(23820075481927109,TerminalTransportLossRowTable.r16.form),(2165461407447919,TerminalTransportLossRowTable.r17.form),(36812843926614623,TerminalTransportLossRowTable.r20.form),(108,TerminalTransportLossRowTable.r22.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 67850471128984114451 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,15567426317503014),(1,3930901051766126),(2,10270484672499204),(3,481186289565704),(4,-12992767132412088),(7,1744399290925697),(8,421061897809651),(9,1082730594367674),(10,721820396245116),(11,1022578894680581),(12,-5413652971838370),(13,2045157789361162),(14,1082730594367674),(15,3368495182477208),(16,661668696558023),(17,60151699687093),(19,2045157789361162),(23,3)]
private def b0wq : List (ℤ × Form) := [(15567426317503014,TerminalTransportLossRowTable.r0.form),(3930901051766126,TerminalTransportLossRowTable.r1.form),(10270484672499204,TerminalTransportLossRowTable.r2.form),(481186289565704,TerminalTransportLossRowTable.r3.form),(-12992767132412088,TerminalTransportLossRowTable.r4.form),(1744399290925697,TerminalTransportLossRowTable.r7.form),(421061897809651,TerminalTransportLossRowTable.r8.form),(1082730594367674,TerminalTransportLossRowTable.r9.form),(721820396245116,TerminalTransportLossRowTable.r10.form),(1022578894680581,TerminalTransportLossRowTable.r11.form),(-5413652971838370,TerminalTransportLossRowTable.r12.form),(2045157789361162,TerminalTransportLossRowTable.r13.form),(1082730594367674,TerminalTransportLossRowTable.r14.form),(3368495182477208,TerminalTransportLossRowTable.r15.form),(661668696558023,TerminalTransportLossRowTable.r16.form),(60151699687093,TerminalTransportLossRowTable.r17.form),(2045157789361162,TerminalTransportLossRowTable.r19.form),(3,TerminalTransportLossRowTable.r23.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 1979697427614060755 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,15567426317503014),(1,3930901051766126),(2,10270484672499204),(3,481186289565704),(4,-12992767132412088),(7,1744399290925697),(8,421061897809651),(9,3127888383728836),(10,721820396245116),(12,-5413652971838370),(13,2045157789361162),(14,1082730594367674),(15,3368495182477208),(16,661668696558023),(17,60151699687093),(20,1022578894680581),(23,3)]
private def b0wq : List (ℤ × Form) := [(15567426317503014,TerminalTransportLossRowTable.r0.form),(3930901051766126,TerminalTransportLossRowTable.r1.form),(10270484672499204,TerminalTransportLossRowTable.r2.form),(481186289565704,TerminalTransportLossRowTable.r3.form),(-12992767132412088,TerminalTransportLossRowTable.r4.form),(1744399290925697,TerminalTransportLossRowTable.r7.form),(421061897809651,TerminalTransportLossRowTable.r8.form),(3127888383728836,TerminalTransportLossRowTable.r9.form),(721820396245116,TerminalTransportLossRowTable.r10.form),(-5413652971838370,TerminalTransportLossRowTable.r12.form),(2045157789361162,TerminalTransportLossRowTable.r13.form),(1082730594367674,TerminalTransportLossRowTable.r14.form),(3368495182477208,TerminalTransportLossRowTable.r15.form),(661668696558023,TerminalTransportLossRowTable.r16.form),(60151699687093,TerminalTransportLossRowTable.r17.form),(1022578894680581,TerminalTransportLossRowTable.r20.form),(3,TerminalTransportLossRowTable.r23.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 1979697427614060755 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,373617952784920776),(1,94341318339865072),(2,246479965278531192),(3,11548788494045992),(4,-311826442516586424),(7,41865587189726881),(8,10105486563037523),(9,25985536876382202),(10,17323691250921468),(11,24541895938805413),(12,-129927684381911010),(13,49083791877610826),(14,25985536876382202),(15,80843892504300184),(16,15880050313344679),(17,1443640937576789),(19,49083791877610826),(24,36)]
private def b0wq : List (ℤ × Form) := [(373617952784920776,TerminalTransportLossRowTable.r0.form),(94341318339865072,TerminalTransportLossRowTable.r1.form),(246479965278531192,TerminalTransportLossRowTable.r2.form),(11548788494045992,TerminalTransportLossRowTable.r3.form),(-311826442516586424,TerminalTransportLossRowTable.r4.form),(41865587189726881,TerminalTransportLossRowTable.r7.form),(10105486563037523,TerminalTransportLossRowTable.r8.form),(25985536876382202,TerminalTransportLossRowTable.r9.form),(17323691250921468,TerminalTransportLossRowTable.r10.form),(24541895938805413,TerminalTransportLossRowTable.r11.form),(-129927684381911010,TerminalTransportLossRowTable.r12.form),(49083791877610826,TerminalTransportLossRowTable.r13.form),(25985536876382202,TerminalTransportLossRowTable.r14.form),(80843892504300184,TerminalTransportLossRowTable.r15.form),(15880050313344679,TerminalTransportLossRowTable.r16.form),(1443640937576789,TerminalTransportLossRowTable.r17.form),(49083791877610826,TerminalTransportLossRowTable.r19.form),(36,TerminalTransportLossRowTable.r24.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 45233647394470838617 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,373617952784920776),(1,94341318339865072),(2,246479965278531192),(3,11548788494045992),(4,-311826442516586424),(7,41865587189726881),(8,10105486563037523),(9,75069328753993028),(10,17323691250921468),(12,-129927684381911010),(13,49083791877610826),(14,25985536876382202),(15,80843892504300184),(16,15880050313344679),(17,1443640937576789),(20,24541895938805413),(24,36)]
private def b0wq : List (ℤ × Form) := [(373617952784920776,TerminalTransportLossRowTable.r0.form),(94341318339865072,TerminalTransportLossRowTable.r1.form),(246479965278531192,TerminalTransportLossRowTable.r2.form),(11548788494045992,TerminalTransportLossRowTable.r3.form),(-311826442516586424,TerminalTransportLossRowTable.r4.form),(41865587189726881,TerminalTransportLossRowTable.r7.form),(10105486563037523,TerminalTransportLossRowTable.r8.form),(75069328753993028,TerminalTransportLossRowTable.r9.form),(17323691250921468,TerminalTransportLossRowTable.r10.form),(-129927684381911010,TerminalTransportLossRowTable.r12.form),(49083791877610826,TerminalTransportLossRowTable.r13.form),(25985536876382202,TerminalTransportLossRowTable.r14.form),(80843892504300184,TerminalTransportLossRowTable.r15.form),(15880050313344679,TerminalTransportLossRowTable.r16.form),(1443640937576789,TerminalTransportLossRowTable.r17.form),(24541895938805413,TerminalTransportLossRowTable.r20.form),(36,TerminalTransportLossRowTable.r24.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 45233647394470838617 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,1120854694299789768),(1,283024875585649808),(2,739474896050218440),(3,34645412831406920),(4,-935479233065928600),(7,125596748883851525),(8,30316456627136575),(9,77956602755494050),(10,51971068503662700),(11,73625680380188825),(12,-389783013777470250),(13,147251360760377650),(14,77956602755494050),(15,242531653017092600),(16,47640146128357475),(17,4330922375305225),(19,147251360760377650),(25,108)]
private def b0wq : List (ℤ × Form) := [(1120854694299789768,TerminalTransportLossRowTable.r0.form),(283024875585649808,TerminalTransportLossRowTable.r1.form),(739474896050218440,TerminalTransportLossRowTable.r2.form),(34645412831406920,TerminalTransportLossRowTable.r3.form),(-935479233065928600,TerminalTransportLossRowTable.r4.form),(125596748883851525,TerminalTransportLossRowTable.r7.form),(30316456627136575,TerminalTransportLossRowTable.r8.form),(77956602755494050,TerminalTransportLossRowTable.r9.form),(51971068503662700,TerminalTransportLossRowTable.r10.form),(73625680380188825,TerminalTransportLossRowTable.r11.form),(-389783013777470250,TerminalTransportLossRowTable.r12.form),(147251360760377650,TerminalTransportLossRowTable.r13.form),(77956602755494050,TerminalTransportLossRowTable.r14.form),(242531653017092600,TerminalTransportLossRowTable.r15.form),(47640146128357475,TerminalTransportLossRowTable.r16.form),(4330922375305225,TerminalTransportLossRowTable.r17.form),(147251360760377650,TerminalTransportLossRowTable.r19.form),(108,TerminalTransportLossRowTable.r25.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 142538214713656661309 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,1120854694299789768),(1,283024875585649808),(2,739474896050218440),(3,34645412831406920),(4,-935479233065928600),(7,125596748883851525),(8,30316456627136575),(9,225207963515871700),(10,51971068503662700),(12,-389783013777470250),(13,147251360760377650),(14,77956602755494050),(15,242531653017092600),(16,47640146128357475),(17,4330922375305225),(20,73625680380188825),(25,108)]
private def b0wq : List (ℤ × Form) := [(1120854694299789768,TerminalTransportLossRowTable.r0.form),(283024875585649808,TerminalTransportLossRowTable.r1.form),(739474896050218440,TerminalTransportLossRowTable.r2.form),(34645412831406920,TerminalTransportLossRowTable.r3.form),(-935479233065928600,TerminalTransportLossRowTable.r4.form),(125596748883851525,TerminalTransportLossRowTable.r7.form),(30316456627136575,TerminalTransportLossRowTable.r8.form),(225207963515871700,TerminalTransportLossRowTable.r9.form),(51971068503662700,TerminalTransportLossRowTable.r10.form),(-389783013777470250,TerminalTransportLossRowTable.r12.form),(147251360760377650,TerminalTransportLossRowTable.r13.form),(77956602755494050,TerminalTransportLossRowTable.r14.form),(242531653017092600,TerminalTransportLossRowTable.r15.form),(47640146128357475,TerminalTransportLossRowTable.r16.form),(4330922375305225,TerminalTransportLossRowTable.r17.form),(73625680380188825,TerminalTransportLossRowTable.r20.form),(108,TerminalTransportLossRowTable.r25.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 142538214713656661309 x hx h (by decide)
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate21 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLoss.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLoss.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLoss.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLoss.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLoss.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate19 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate18 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate18 x hx p
  · exact predicate20 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate21 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate21 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate22 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate23 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate24 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate19 x) : False := by
  apply BetaKernel.terminalTransportLoss.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx h
  · exact predicate25 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<18 → BetaKernel.terminalTransportLoss.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLoss.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLoss.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLoss

end Merged_BetaKernelTerminalTransportLossRows
