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
def r3 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 200278016 (n 0 (n (-1088) (n 0 (n (-64) z z) z) (n (-128) (n (-95) z z) z)) (n 128 (n 0 (n (-160) z z) z) (n 128 z z))) (n 0 z (n 512 (n (-224) (n 63 z z) z) (n (-64) z z)))), .le⟩
def r19 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r23 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r24 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r25 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r26 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
def r27 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
end AlphaTerminalEasyFourthRowTable
namespace terminalEasyFourth
open AlphaTerminalEasyFourthRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,27].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,21,27].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [20,22,27].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [21,22,27].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [20,23,27].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [21,23,27].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [20,24,27].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [21,24,27].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [20,25,27].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [21,25,27].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [20,26,27].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [21,26,27].contains i
def active (branch : Fin 12) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11] branch
def Satisfies (branch : Fin 12) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,31600),(3,1920),(5,-1920),(6,3680),(7,120),(8,200),(9,480),(10,120),(11,-880),(12,475),(13,480),(14,640),(15,280),(16,40),(18,5),(19,12),(20,240),(27,640)]
private def b0wq : List (ℤ × Form) := [(31600,AlphaTerminalEasyFourthRowTable.r1.form),(1920,AlphaTerminalEasyFourthRowTable.r3.form),(-1920,AlphaTerminalEasyFourthRowTable.r5.form),(3680,AlphaTerminalEasyFourthRowTable.r6.form),(120,AlphaTerminalEasyFourthRowTable.r7.form),(200,AlphaTerminalEasyFourthRowTable.r8.form),(480,AlphaTerminalEasyFourthRowTable.r9.form),(120,AlphaTerminalEasyFourthRowTable.r10.form),(-880,AlphaTerminalEasyFourthRowTable.r11.form),(475,AlphaTerminalEasyFourthRowTable.r12.form),(480,AlphaTerminalEasyFourthRowTable.r13.form),(640,AlphaTerminalEasyFourthRowTable.r14.form),(280,AlphaTerminalEasyFourthRowTable.r15.form),(40,AlphaTerminalEasyFourthRowTable.r16.form),(5,AlphaTerminalEasyFourthRowTable.r18.form),(12,AlphaTerminalEasyFourthRowTable.r19.form),(240,AlphaTerminalEasyFourthRowTable.r20.form),(640,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1878713028 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,31600),(3,1920),(5,-1920),(6,3680),(7,120),(8,200),(9,720),(11,-880),(12,475),(13,480),(14,640),(15,280),(16,40),(18,5),(19,12),(21,120),(27,640)]
private def b0wq : List (ℤ × Form) := [(31600,AlphaTerminalEasyFourthRowTable.r1.form),(1920,AlphaTerminalEasyFourthRowTable.r3.form),(-1920,AlphaTerminalEasyFourthRowTable.r5.form),(3680,AlphaTerminalEasyFourthRowTable.r6.form),(120,AlphaTerminalEasyFourthRowTable.r7.form),(200,AlphaTerminalEasyFourthRowTable.r8.form),(720,AlphaTerminalEasyFourthRowTable.r9.form),(-880,AlphaTerminalEasyFourthRowTable.r11.form),(475,AlphaTerminalEasyFourthRowTable.r12.form),(480,AlphaTerminalEasyFourthRowTable.r13.form),(640,AlphaTerminalEasyFourthRowTable.r14.form),(280,AlphaTerminalEasyFourthRowTable.r15.form),(40,AlphaTerminalEasyFourthRowTable.r16.form),(5,AlphaTerminalEasyFourthRowTable.r18.form),(12,AlphaTerminalEasyFourthRowTable.r19.form),(120,AlphaTerminalEasyFourthRowTable.r21.form),(640,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1878713028 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,505088),(3,30720),(4,192),(5,-30720),(6,58336),(7,1896),(8,3160),(9,7584),(10,1896),(11,-13904),(12,7505),(13,7584),(14,10112),(15,4424),(16,632),(18,79),(20,3792),(22,192),(27,10112)]
private def b0wq : List (ℤ × Form) := [(505088,AlphaTerminalEasyFourthRowTable.r1.form),(30720,AlphaTerminalEasyFourthRowTable.r3.form),(192,AlphaTerminalEasyFourthRowTable.r4.form),(-30720,AlphaTerminalEasyFourthRowTable.r5.form),(58336,AlphaTerminalEasyFourthRowTable.r6.form),(1896,AlphaTerminalEasyFourthRowTable.r7.form),(3160,AlphaTerminalEasyFourthRowTable.r8.form),(7584,AlphaTerminalEasyFourthRowTable.r9.form),(1896,AlphaTerminalEasyFourthRowTable.r10.form),(-13904,AlphaTerminalEasyFourthRowTable.r11.form),(7505,AlphaTerminalEasyFourthRowTable.r12.form),(7584,AlphaTerminalEasyFourthRowTable.r13.form),(10112,AlphaTerminalEasyFourthRowTable.r14.form),(4424,AlphaTerminalEasyFourthRowTable.r15.form),(632,AlphaTerminalEasyFourthRowTable.r16.form),(79,AlphaTerminalEasyFourthRowTable.r18.form),(3792,AlphaTerminalEasyFourthRowTable.r20.form),(192,AlphaTerminalEasyFourthRowTable.r22.form),(10112,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 30095101776 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,505088),(3,30720),(4,192),(5,-30720),(6,58336),(7,1896),(8,3160),(9,11376),(11,-13904),(12,7505),(13,7584),(14,10112),(15,4424),(16,632),(18,79),(21,1896),(22,192),(27,10112)]
private def b0wq : List (ℤ × Form) := [(505088,AlphaTerminalEasyFourthRowTable.r1.form),(30720,AlphaTerminalEasyFourthRowTable.r3.form),(192,AlphaTerminalEasyFourthRowTable.r4.form),(-30720,AlphaTerminalEasyFourthRowTable.r5.form),(58336,AlphaTerminalEasyFourthRowTable.r6.form),(1896,AlphaTerminalEasyFourthRowTable.r7.form),(3160,AlphaTerminalEasyFourthRowTable.r8.form),(11376,AlphaTerminalEasyFourthRowTable.r9.form),(-13904,AlphaTerminalEasyFourthRowTable.r11.form),(7505,AlphaTerminalEasyFourthRowTable.r12.form),(7584,AlphaTerminalEasyFourthRowTable.r13.form),(10112,AlphaTerminalEasyFourthRowTable.r14.form),(4424,AlphaTerminalEasyFourthRowTable.r15.form),(632,AlphaTerminalEasyFourthRowTable.r16.form),(79,AlphaTerminalEasyFourthRowTable.r18.form),(1896,AlphaTerminalEasyFourthRowTable.r21.form),(192,AlphaTerminalEasyFourthRowTable.r22.form),(10112,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 30095101776 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,176347568769316816),(2,150669585920),(4,-138589530076666816),(5,176509428433855424),(7,3893590333099752),(8,4091055572465284),(9,15574361332399008),(10,3893590333099752),(11,-28552995776064848),(12,20208651700588457),(13,15574361332399008),(14,20765815109865344),(15,11483305759933724),(16,3696125093734220),(17,4796523298735272),(18,162232930545823),(20,7787180666199504),(23,32),(27,15855189513208224)]
private def b0wq : List (ℤ × Form) := [(176347568769316816,AlphaTerminalEasyFourthRowTable.r0.form),(150669585920,AlphaTerminalEasyFourthRowTable.r2.form),(-138589530076666816,AlphaTerminalEasyFourthRowTable.r4.form),(176509428433855424,AlphaTerminalEasyFourthRowTable.r5.form),(3893590333099752,AlphaTerminalEasyFourthRowTable.r7.form),(4091055572465284,AlphaTerminalEasyFourthRowTable.r8.form),(15574361332399008,AlphaTerminalEasyFourthRowTable.r9.form),(3893590333099752,AlphaTerminalEasyFourthRowTable.r10.form),(-28552995776064848,AlphaTerminalEasyFourthRowTable.r11.form),(20208651700588457,AlphaTerminalEasyFourthRowTable.r12.form),(15574361332399008,AlphaTerminalEasyFourthRowTable.r13.form),(20765815109865344,AlphaTerminalEasyFourthRowTable.r14.form),(11483305759933724,AlphaTerminalEasyFourthRowTable.r15.form),(3696125093734220,AlphaTerminalEasyFourthRowTable.r16.form),(4796523298735272,AlphaTerminalEasyFourthRowTable.r17.form),(162232930545823,AlphaTerminalEasyFourthRowTable.r18.form),(7787180666199504,AlphaTerminalEasyFourthRowTable.r20.form),(32,AlphaTerminalEasyFourthRowTable.r23.form),(15855189513208224,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 34711296794423386052 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,176347568769316816),(2,150669585920),(4,-138589530076666816),(5,176509428433855424),(7,3893590333099752),(8,4091055572465284),(9,23361541998598512),(11,-28552995776064848),(12,20208651700588457),(13,15574361332399008),(14,20765815109865344),(15,11483305759933724),(16,3696125093734220),(17,4796523298735272),(18,162232930545823),(21,3893590333099752),(23,32),(27,15855189513208224)]
private def b0wq : List (ℤ × Form) := [(176347568769316816,AlphaTerminalEasyFourthRowTable.r0.form),(150669585920,AlphaTerminalEasyFourthRowTable.r2.form),(-138589530076666816,AlphaTerminalEasyFourthRowTable.r4.form),(176509428433855424,AlphaTerminalEasyFourthRowTable.r5.form),(3893590333099752,AlphaTerminalEasyFourthRowTable.r7.form),(4091055572465284,AlphaTerminalEasyFourthRowTable.r8.form),(23361541998598512,AlphaTerminalEasyFourthRowTable.r9.form),(-28552995776064848,AlphaTerminalEasyFourthRowTable.r11.form),(20208651700588457,AlphaTerminalEasyFourthRowTable.r12.form),(15574361332399008,AlphaTerminalEasyFourthRowTable.r13.form),(20765815109865344,AlphaTerminalEasyFourthRowTable.r14.form),(11483305759933724,AlphaTerminalEasyFourthRowTable.r15.form),(3696125093734220,AlphaTerminalEasyFourthRowTable.r16.form),(4796523298735272,AlphaTerminalEasyFourthRowTable.r17.form),(162232930545823,AlphaTerminalEasyFourthRowTable.r18.form),(3893590333099752,AlphaTerminalEasyFourthRowTable.r21.form),(32,AlphaTerminalEasyFourthRowTable.r23.form),(15855189513208224,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 34711296794423386052 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,264521677812973552),(2,436926896640),(4,-207884274118593408),(5,264773666724236096),(7,5840595589505208),(8,6137741477454468),(9,23362382358020832),(10,5840595589505208),(11,-42831034323038192),(12,30312193218566539),(13,23362382358020832),(14,31149843144027776),(15,17224640880566364),(16,5543449701555948),(17,7193169010108424),(18,243358149562717),(20,11681191179010416),(24,48),(27,23781026446105216)]
private def b0wq : List (ℤ × Form) := [(264521677812973552,AlphaTerminalEasyFourthRowTable.r0.form),(436926896640,AlphaTerminalEasyFourthRowTable.r2.form),(-207884274118593408,AlphaTerminalEasyFourthRowTable.r4.form),(264773666724236096,AlphaTerminalEasyFourthRowTable.r5.form),(5840595589505208,AlphaTerminalEasyFourthRowTable.r7.form),(6137741477454468,AlphaTerminalEasyFourthRowTable.r8.form),(23362382358020832,AlphaTerminalEasyFourthRowTable.r9.form),(5840595589505208,AlphaTerminalEasyFourthRowTable.r10.form),(-42831034323038192,AlphaTerminalEasyFourthRowTable.r11.form),(30312193218566539,AlphaTerminalEasyFourthRowTable.r12.form),(23362382358020832,AlphaTerminalEasyFourthRowTable.r13.form),(31149843144027776,AlphaTerminalEasyFourthRowTable.r14.form),(17224640880566364,AlphaTerminalEasyFourthRowTable.r15.form),(5543449701555948,AlphaTerminalEasyFourthRowTable.r16.form),(7193169010108424,AlphaTerminalEasyFourthRowTable.r17.form),(243358149562717,AlphaTerminalEasyFourthRowTable.r18.form),(11681191179010416,AlphaTerminalEasyFourthRowTable.r20.form),(48,AlphaTerminalEasyFourthRowTable.r24.form),(23781026446105216,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 53643806332251521332 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,264521677812973552),(2,436926896640),(4,-207884274118593408),(5,264773666724236096),(7,5840595589505208),(8,6137741477454468),(9,35043573537031248),(11,-42831034323038192),(12,30312193218566539),(13,23362382358020832),(14,31149843144027776),(15,17224640880566364),(16,5543449701555948),(17,7193169010108424),(18,243358149562717),(21,5840595589505208),(24,48),(27,23781026446105216)]
private def b0wq : List (ℤ × Form) := [(264521677812973552,AlphaTerminalEasyFourthRowTable.r0.form),(436926896640,AlphaTerminalEasyFourthRowTable.r2.form),(-207884274118593408,AlphaTerminalEasyFourthRowTable.r4.form),(264773666724236096,AlphaTerminalEasyFourthRowTable.r5.form),(5840595589505208,AlphaTerminalEasyFourthRowTable.r7.form),(6137741477454468,AlphaTerminalEasyFourthRowTable.r8.form),(35043573537031248,AlphaTerminalEasyFourthRowTable.r9.form),(-42831034323038192,AlphaTerminalEasyFourthRowTable.r11.form),(30312193218566539,AlphaTerminalEasyFourthRowTable.r12.form),(23362382358020832,AlphaTerminalEasyFourthRowTable.r13.form),(31149843144027776,AlphaTerminalEasyFourthRowTable.r14.form),(17224640880566364,AlphaTerminalEasyFourthRowTable.r15.form),(5543449701555948,AlphaTerminalEasyFourthRowTable.r16.form),(7193169010108424,AlphaTerminalEasyFourthRowTable.r17.form),(243358149562717,AlphaTerminalEasyFourthRowTable.r18.form),(5840595589505208,AlphaTerminalEasyFourthRowTable.r21.form),(48,AlphaTerminalEasyFourthRowTable.r24.form),(23781026446105216,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 53643806332251521332 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,88173784340571480),(2,75334792960),(4,-69294765003685872),(5,88254714172800064),(7,1946795165576472),(8,2045527785209862),(9,7787180662305888),(10,1946795165576472),(11,-14276497880894128),(12,10104325845242051),(13,7787180662305888),(14,10382907549741184),(15,5741652877096026),(16,1848062545943082),(17,2398261648168516),(18,81116465232353),(20,3893590331152944),(25,8),(27,7927594752640416)]
private def b0wq : List (ℤ × Form) := [(88173784340571480,AlphaTerminalEasyFourthRowTable.r0.form),(75334792960,AlphaTerminalEasyFourthRowTable.r2.form),(-69294765003685872,AlphaTerminalEasyFourthRowTable.r4.form),(88254714172800064,AlphaTerminalEasyFourthRowTable.r5.form),(1946795165576472,AlphaTerminalEasyFourthRowTable.r7.form),(2045527785209862,AlphaTerminalEasyFourthRowTable.r8.form),(7787180662305888,AlphaTerminalEasyFourthRowTable.r9.form),(1946795165576472,AlphaTerminalEasyFourthRowTable.r10.form),(-14276497880894128,AlphaTerminalEasyFourthRowTable.r11.form),(10104325845242051,AlphaTerminalEasyFourthRowTable.r12.form),(7787180662305888,AlphaTerminalEasyFourthRowTable.r13.form),(10382907549741184,AlphaTerminalEasyFourthRowTable.r14.form),(5741652877096026,AlphaTerminalEasyFourthRowTable.r15.form),(1848062545943082,AlphaTerminalEasyFourthRowTable.r16.form),(2398261648168516,AlphaTerminalEasyFourthRowTable.r17.form),(81116465232353,AlphaTerminalEasyFourthRowTable.r18.form),(3893590331152944,AlphaTerminalEasyFourthRowTable.r20.form),(8,AlphaTerminalEasyFourthRowTable.r25.form),(7927594752640416,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 17355648388035281394 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,88173784340571480),(2,75334792960),(4,-69294765003685872),(5,88254714172800064),(7,1946795165576472),(8,2045527785209862),(9,11680770993458832),(11,-14276497880894128),(12,10104325845242051),(13,7787180662305888),(14,10382907549741184),(15,5741652877096026),(16,1848062545943082),(17,2398261648168516),(18,81116465232353),(21,1946795165576472),(25,8),(27,7927594752640416)]
private def b0wq : List (ℤ × Form) := [(88173784340571480,AlphaTerminalEasyFourthRowTable.r0.form),(75334792960,AlphaTerminalEasyFourthRowTable.r2.form),(-69294765003685872,AlphaTerminalEasyFourthRowTable.r4.form),(88254714172800064,AlphaTerminalEasyFourthRowTable.r5.form),(1946795165576472,AlphaTerminalEasyFourthRowTable.r7.form),(2045527785209862,AlphaTerminalEasyFourthRowTable.r8.form),(11680770993458832,AlphaTerminalEasyFourthRowTable.r9.form),(-14276497880894128,AlphaTerminalEasyFourthRowTable.r11.form),(10104325845242051,AlphaTerminalEasyFourthRowTable.r12.form),(7787180662305888,AlphaTerminalEasyFourthRowTable.r13.form),(10382907549741184,AlphaTerminalEasyFourthRowTable.r14.form),(5741652877096026,AlphaTerminalEasyFourthRowTable.r15.form),(1848062545943082,AlphaTerminalEasyFourthRowTable.r16.form),(2398261648168516,AlphaTerminalEasyFourthRowTable.r17.form),(81116465232353,AlphaTerminalEasyFourthRowTable.r18.form),(1946795165576472,AlphaTerminalEasyFourthRowTable.r21.form),(8,AlphaTerminalEasyFourthRowTable.r25.form),(7927594752640416,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 17355648388035281394 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,529043355361425536),(2,873853793280),(4,-415768548029301600),(5,529547333183706304),(7,11681191173169992),(8,12275482948772256),(9,46724764692679968),(10,11681191173169992),(11,-85662068603246608),(12,60624386406820013),(13,46724764692679968),(14,62299686256906624),(15,34449281743907712),(16,11086899397567728),(17,14386338013022128),(18,486716298882083),(20,23362382346339984),(26,48),(27,47562052868428256)]
private def b0wq : List (ℤ × Form) := [(529043355361425536,AlphaTerminalEasyFourthRowTable.r0.form),(873853793280,AlphaTerminalEasyFourthRowTable.r2.form),(-415768548029301600,AlphaTerminalEasyFourthRowTable.r4.form),(529547333183706304,AlphaTerminalEasyFourthRowTable.r5.form),(11681191173169992,AlphaTerminalEasyFourthRowTable.r7.form),(12275482948772256,AlphaTerminalEasyFourthRowTable.r8.form),(46724764692679968,AlphaTerminalEasyFourthRowTable.r9.form),(11681191173169992,AlphaTerminalEasyFourthRowTable.r10.form),(-85662068603246608,AlphaTerminalEasyFourthRowTable.r11.form),(60624386406820013,AlphaTerminalEasyFourthRowTable.r12.form),(46724764692679968,AlphaTerminalEasyFourthRowTable.r13.form),(62299686256906624,AlphaTerminalEasyFourthRowTable.r14.form),(34449281743907712,AlphaTerminalEasyFourthRowTable.r15.form),(11086899397567728,AlphaTerminalEasyFourthRowTable.r16.form),(14386338013022128,AlphaTerminalEasyFourthRowTable.r17.form),(486716298882083,AlphaTerminalEasyFourthRowTable.r18.form),(23362382346339984,AlphaTerminalEasyFourthRowTable.r20.form),(48,AlphaTerminalEasyFourthRowTable.r26.form),(47562052868428256,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 107287612609444572872 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,529043355361425536),(2,873853793280),(4,-415768548029301600),(5,529547333183706304),(7,11681191173169992),(8,12275482948772256),(9,70087147039019952),(11,-85662068603246608),(12,60624386406820013),(13,46724764692679968),(14,62299686256906624),(15,34449281743907712),(16,11086899397567728),(17,14386338013022128),(18,486716298882083),(21,11681191173169992),(26,48),(27,47562052868428256)]
private def b0wq : List (ℤ × Form) := [(529043355361425536,AlphaTerminalEasyFourthRowTable.r0.form),(873853793280,AlphaTerminalEasyFourthRowTable.r2.form),(-415768548029301600,AlphaTerminalEasyFourthRowTable.r4.form),(529547333183706304,AlphaTerminalEasyFourthRowTable.r5.form),(11681191173169992,AlphaTerminalEasyFourthRowTable.r7.form),(12275482948772256,AlphaTerminalEasyFourthRowTable.r8.form),(70087147039019952,AlphaTerminalEasyFourthRowTable.r9.form),(-85662068603246608,AlphaTerminalEasyFourthRowTable.r11.form),(60624386406820013,AlphaTerminalEasyFourthRowTable.r12.form),(46724764692679968,AlphaTerminalEasyFourthRowTable.r13.form),(62299686256906624,AlphaTerminalEasyFourthRowTable.r14.form),(34449281743907712,AlphaTerminalEasyFourthRowTable.r15.form),(11086899397567728,AlphaTerminalEasyFourthRowTable.r16.form),(14386338013022128,AlphaTerminalEasyFourthRowTable.r17.form),(486716298882083,AlphaTerminalEasyFourthRowTable.r18.form),(11681191173169992,AlphaTerminalEasyFourthRowTable.r21.form),(48,AlphaTerminalEasyFourthRowTable.r26.form),(47562052868428256,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 107287612609444572872 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (x 3)) ≤ (((((x 10) / (2 : ℚ)) - ((x 17) + (x 19))) + (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 3)) + ((-1 : ℚ) * (x 5)) + ((-4 : ℚ) * (x 6))) / (2 : ℚ))) + ((3 : ℚ) * (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 3)) + ((-1 : ℚ) * (x 5)) + ((-4 : ℚ) * (x 6))) / (2 : ℚ))) + (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (x 3))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalEasyFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate22 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalEasyFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalEasyFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalEasyFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalEasyFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
  row27 : Predicate27 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate22 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate21 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate27 x hx n1
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
  · exact predicate27 x hx n1
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
  · exact predicate27 x hx n1
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalEasyFourth.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) (n1 : Predicate27 x) : False := by
  apply BetaKernel.terminalEasyFourth.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalEasyFourth.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h
  · exact exclude_case0 x hx rows p h source.row27
  · exact exclude_case1 x hx rows p h source.row27
  · exact exclude_case2 x hx rows p h source.row27
  · exact exclude_case3 x hx rows p h source.row27
  · exact exclude_case4 x hx rows p h source.row27
  · exact exclude_case5 x hx rows p h source.row27
  · exact exclude_case6 x hx rows p h source.row27
  · exact exclude_case7 x hx rows p h source.row27
  · exact exclude_case8 x hx rows p h source.row27
  · exact exclude_case9 x hx rows p h source.row27
  · exact exclude_case10 x hx rows p h source.row27
  · exact exclude_case11 x hx rows p h source.row27
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalEasyFourth

end Merged_BetaKernelAlphaTerminalEasyFourthRows
