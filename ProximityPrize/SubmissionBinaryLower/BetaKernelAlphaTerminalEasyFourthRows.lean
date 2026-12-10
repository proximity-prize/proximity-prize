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
def r3 : Row := ⟨(n (-36773) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r4 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r5 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r6 : Row := ⟨(n (-433613) (n 1 (n 2 z z) z) z), .lt⟩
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
def r18 : Row := ⟨(n 200278016 (n 0 (n (-1088) (n 0 (n (-64) z z) z) (n (-128) (n (-95) z z) z)) (n 128 (n 0 (n (-160) z z) z) (n 128 z z))) (n 0 z (n 640 (n (-224) (n 63 z z) z) (n (-64) z z)))), .le⟩
def r19 : Row := ⟨(n 210927319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 216170194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r23 : Row := ⟨(n (-23883137167532067343652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r24 : Row := ⟨(n (-23883103459339244295738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r25 : Row := ⟨(n (-47766274311180953965270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r26 : Row := ⟨(n (-47766206894795307869442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
private def b0w : Weights := [(1,32240),(3,1920),(5,-1920),(6,3680),(7,120),(8,200),(9,480),(10,120),(11,-880),(12,475),(13,480),(14,640),(15,280),(16,40),(18,5),(19,12),(20,240),(27,640)]
private def b0wq : List (ℤ × Form) := [(32240,AlphaTerminalEasyFourthRowTable.r1.form),(1920,AlphaTerminalEasyFourthRowTable.r3.form),(-1920,AlphaTerminalEasyFourthRowTable.r5.form),(3680,AlphaTerminalEasyFourthRowTable.r6.form),(120,AlphaTerminalEasyFourthRowTable.r7.form),(200,AlphaTerminalEasyFourthRowTable.r8.form),(480,AlphaTerminalEasyFourthRowTable.r9.form),(120,AlphaTerminalEasyFourthRowTable.r10.form),(-880,AlphaTerminalEasyFourthRowTable.r11.form),(475,AlphaTerminalEasyFourthRowTable.r12.form),(480,AlphaTerminalEasyFourthRowTable.r13.form),(640,AlphaTerminalEasyFourthRowTable.r14.form),(280,AlphaTerminalEasyFourthRowTable.r15.form),(40,AlphaTerminalEasyFourthRowTable.r16.form),(5,AlphaTerminalEasyFourthRowTable.r18.form),(12,AlphaTerminalEasyFourthRowTable.r19.form),(240,AlphaTerminalEasyFourthRowTable.r20.form),(640,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 1866227428 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(1,32240),(3,1920),(5,-1920),(6,3680),(7,120),(8,200),(9,720),(11,-880),(12,475),(13,480),(14,640),(15,280),(16,40),(18,5),(19,12),(21,120),(27,640)]
private def b0wq : List (ℤ × Form) := [(32240,AlphaTerminalEasyFourthRowTable.r1.form),(1920,AlphaTerminalEasyFourthRowTable.r3.form),(-1920,AlphaTerminalEasyFourthRowTable.r5.form),(3680,AlphaTerminalEasyFourthRowTable.r6.form),(120,AlphaTerminalEasyFourthRowTable.r7.form),(200,AlphaTerminalEasyFourthRowTable.r8.form),(720,AlphaTerminalEasyFourthRowTable.r9.form),(-880,AlphaTerminalEasyFourthRowTable.r11.form),(475,AlphaTerminalEasyFourthRowTable.r12.form),(480,AlphaTerminalEasyFourthRowTable.r13.form),(640,AlphaTerminalEasyFourthRowTable.r14.form),(280,AlphaTerminalEasyFourthRowTable.r15.form),(40,AlphaTerminalEasyFourthRowTable.r16.form),(5,AlphaTerminalEasyFourthRowTable.r18.form),(12,AlphaTerminalEasyFourthRowTable.r19.form),(120,AlphaTerminalEasyFourthRowTable.r21.form),(640,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 1866227428 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(1,515200),(3,30720),(4,192),(5,-30720),(6,58336),(7,1896),(8,3160),(9,7584),(10,1896),(11,-13904),(12,7505),(13,7584),(14,10112),(15,4424),(16,632),(18,79),(20,3792),(22,192),(27,10112)]
private def b0wq : List (ℤ × Form) := [(515200,AlphaTerminalEasyFourthRowTable.r1.form),(30720,AlphaTerminalEasyFourthRowTable.r3.form),(192,AlphaTerminalEasyFourthRowTable.r4.form),(-30720,AlphaTerminalEasyFourthRowTable.r5.form),(58336,AlphaTerminalEasyFourthRowTable.r6.form),(1896,AlphaTerminalEasyFourthRowTable.r7.form),(3160,AlphaTerminalEasyFourthRowTable.r8.form),(7584,AlphaTerminalEasyFourthRowTable.r9.form),(1896,AlphaTerminalEasyFourthRowTable.r10.form),(-13904,AlphaTerminalEasyFourthRowTable.r11.form),(7505,AlphaTerminalEasyFourthRowTable.r12.form),(7584,AlphaTerminalEasyFourthRowTable.r13.form),(10112,AlphaTerminalEasyFourthRowTable.r14.form),(4424,AlphaTerminalEasyFourthRowTable.r15.form),(632,AlphaTerminalEasyFourthRowTable.r16.form),(79,AlphaTerminalEasyFourthRowTable.r18.form),(3792,AlphaTerminalEasyFourthRowTable.r20.form),(192,AlphaTerminalEasyFourthRowTable.r22.form),(10112,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 29895244592 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(1,515200),(3,30720),(4,192),(5,-30720),(6,58336),(7,1896),(8,3160),(9,11376),(11,-13904),(12,7505),(13,7584),(14,10112),(15,4424),(16,632),(18,79),(21,1896),(22,192),(27,10112)]
private def b0wq : List (ℤ × Form) := [(515200,AlphaTerminalEasyFourthRowTable.r1.form),(30720,AlphaTerminalEasyFourthRowTable.r3.form),(192,AlphaTerminalEasyFourthRowTable.r4.form),(-30720,AlphaTerminalEasyFourthRowTable.r5.form),(58336,AlphaTerminalEasyFourthRowTable.r6.form),(1896,AlphaTerminalEasyFourthRowTable.r7.form),(3160,AlphaTerminalEasyFourthRowTable.r8.form),(11376,AlphaTerminalEasyFourthRowTable.r9.form),(-13904,AlphaTerminalEasyFourthRowTable.r11.form),(7505,AlphaTerminalEasyFourthRowTable.r12.form),(7584,AlphaTerminalEasyFourthRowTable.r13.form),(10112,AlphaTerminalEasyFourthRowTable.r14.form),(4424,AlphaTerminalEasyFourthRowTable.r15.form),(632,AlphaTerminalEasyFourthRowTable.r16.form),(79,AlphaTerminalEasyFourthRowTable.r18.form),(1896,AlphaTerminalEasyFourthRowTable.r21.form),(192,AlphaTerminalEasyFourthRowTable.r22.form),(10112,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 29895244592 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(0,2297709847778584944),(2,1958704616960),(4,-1801663890996668608),(5,2647641426507831360),(7,58403854996496280),(8,96013216106145964),(9,233615419985985120),(10,58403854996496280),(11,-428294936640972720),(12,233835010470493447),(13,233615419985985120),(14,311487226647980160),(15,137602203879839156),(16,20794493886846596),(17,2653084442695672),(18,2433493958187345),(20,116807709992992560),(23,416),(27,133437110787178208)]
private def b0wq : List (ℤ × Form) := [(2297709847778584944,AlphaTerminalEasyFourthRowTable.r0.form),(1958704616960,AlphaTerminalEasyFourthRowTable.r2.form),(-1801663890996668608,AlphaTerminalEasyFourthRowTable.r4.form),(2647641426507831360,AlphaTerminalEasyFourthRowTable.r5.form),(58403854996496280,AlphaTerminalEasyFourthRowTable.r7.form),(96013216106145964,AlphaTerminalEasyFourthRowTable.r8.form),(233615419985985120,AlphaTerminalEasyFourthRowTable.r9.form),(58403854996496280,AlphaTerminalEasyFourthRowTable.r10.form),(-428294936640972720,AlphaTerminalEasyFourthRowTable.r11.form),(233835010470493447,AlphaTerminalEasyFourthRowTable.r12.form),(233615419985985120,AlphaTerminalEasyFourthRowTable.r13.form),(311487226647980160,AlphaTerminalEasyFourthRowTable.r14.form),(137602203879839156,AlphaTerminalEasyFourthRowTable.r15.form),(20794493886846596,AlphaTerminalEasyFourthRowTable.r16.form),(2653084442695672,AlphaTerminalEasyFourthRowTable.r17.form),(2433493958187345,AlphaTerminalEasyFourthRowTable.r18.form),(116807709992992560,AlphaTerminalEasyFourthRowTable.r20.form),(416,AlphaTerminalEasyFourthRowTable.r23.form),(133437110787178208,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 673678254312308811532 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(0,2297709847778584944),(2,1958704616960),(4,-1801663890996668608),(5,2647641426507831360),(7,58403854996496280),(8,96013216106145964),(9,350423129978977680),(11,-428294936640972720),(12,233835010470493447),(13,233615419985985120),(14,311487226647980160),(15,137602203879839156),(16,20794493886846596),(17,2653084442695672),(18,2433493958187345),(21,58403854996496280),(23,416),(27,133437110787178208)]
private def b0wq : List (ℤ × Form) := [(2297709847778584944,AlphaTerminalEasyFourthRowTable.r0.form),(1958704616960,AlphaTerminalEasyFourthRowTable.r2.form),(-1801663890996668608,AlphaTerminalEasyFourthRowTable.r4.form),(2647641426507831360,AlphaTerminalEasyFourthRowTable.r5.form),(58403854996496280,AlphaTerminalEasyFourthRowTable.r7.form),(96013216106145964,AlphaTerminalEasyFourthRowTable.r8.form),(350423129978977680,AlphaTerminalEasyFourthRowTable.r9.form),(-428294936640972720,AlphaTerminalEasyFourthRowTable.r11.form),(233835010470493447,AlphaTerminalEasyFourthRowTable.r12.form),(233615419985985120,AlphaTerminalEasyFourthRowTable.r13.form),(311487226647980160,AlphaTerminalEasyFourthRowTable.r14.form),(137602203879839156,AlphaTerminalEasyFourthRowTable.r15.form),(20794493886846596,AlphaTerminalEasyFourthRowTable.r16.form),(2653084442695672,AlphaTerminalEasyFourthRowTable.r17.form),(2433493958187345,AlphaTerminalEasyFourthRowTable.r18.form),(58403854996496280,AlphaTerminalEasyFourthRowTable.r21.form),(416,AlphaTerminalEasyFourthRowTable.r23.form),(133437110787178208,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 673678254312308811532 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(0,1148856424118221040),(2,1893349885440),(4,-900831854513904768),(5,1323868333621180480),(7,29202977947526040),(8,48012396897155124),(9,116811911790104160),(10,29202977947526040),(11,-214155171615190960),(12,116913587073067127),(13,116811911790104160),(14,155749215720138880),(15,68799514892949036),(16,10393558997896956),(17,1318466030776552),(18,1216790747813585),(20,58405955895052080),(24,208),(27,66709630931756864)]
private def b0wq : List (ℤ × Form) := [(1148856424118221040,AlphaTerminalEasyFourthRowTable.r0.form),(1893349885440,AlphaTerminalEasyFourthRowTable.r2.form),(-900831854513904768,AlphaTerminalEasyFourthRowTable.r4.form),(1323868333621180480,AlphaTerminalEasyFourthRowTable.r5.form),(29202977947526040,AlphaTerminalEasyFourthRowTable.r7.form),(48012396897155124,AlphaTerminalEasyFourthRowTable.r8.form),(116811911790104160,AlphaTerminalEasyFourthRowTable.r9.form),(29202977947526040,AlphaTerminalEasyFourthRowTable.r10.form),(-214155171615190960,AlphaTerminalEasyFourthRowTable.r11.form),(116913587073067127,AlphaTerminalEasyFourthRowTable.r12.form),(116811911790104160,AlphaTerminalEasyFourthRowTable.r13.form),(155749215720138880,AlphaTerminalEasyFourthRowTable.r14.form),(68799514892949036,AlphaTerminalEasyFourthRowTable.r15.form),(10393558997896956,AlphaTerminalEasyFourthRowTable.r16.form),(1318466030776552,AlphaTerminalEasyFourthRowTable.r17.form),(1216790747813585,AlphaTerminalEasyFourthRowTable.r18.form),(58405955895052080,AlphaTerminalEasyFourthRowTable.r20.form),(208,AlphaTerminalEasyFourthRowTable.r24.form),(66709630931756864,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 343670806529050319780 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(0,1148856424118221040),(2,1893349885440),(4,-900831854513904768),(5,1323868333621180480),(7,29202977947526040),(8,48012396897155124),(9,175217867685156240),(11,-214155171615190960),(12,116913587073067127),(13,116811911790104160),(14,155749215720138880),(15,68799514892949036),(16,10393558997896956),(17,1318466030776552),(18,1216790747813585),(21,29202977947526040),(24,208),(27,66709630931756864)]
private def b0wq : List (ℤ × Form) := [(1148856424118221040,AlphaTerminalEasyFourthRowTable.r0.form),(1893349885440,AlphaTerminalEasyFourthRowTable.r2.form),(-900831854513904768,AlphaTerminalEasyFourthRowTable.r4.form),(1323868333621180480,AlphaTerminalEasyFourthRowTable.r5.form),(29202977947526040,AlphaTerminalEasyFourthRowTable.r7.form),(48012396897155124,AlphaTerminalEasyFourthRowTable.r8.form),(175217867685156240,AlphaTerminalEasyFourthRowTable.r9.form),(-214155171615190960,AlphaTerminalEasyFourthRowTable.r11.form),(116913587073067127,AlphaTerminalEasyFourthRowTable.r12.form),(116811911790104160,AlphaTerminalEasyFourthRowTable.r13.form),(155749215720138880,AlphaTerminalEasyFourthRowTable.r14.form),(68799514892949036,AlphaTerminalEasyFourthRowTable.r15.form),(10393558997896956,AlphaTerminalEasyFourthRowTable.r16.form),(1318466030776552,AlphaTerminalEasyFourthRowTable.r17.form),(1216790747813585,AlphaTerminalEasyFourthRowTable.r18.form),(29202977947526040,AlphaTerminalEasyFourthRowTable.r21.form),(208,AlphaTerminalEasyFourthRowTable.r24.form),(66709630931756864,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 343670806529050319780 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(0,1148854923314864536),(2,979352308480),(4,-900831945047916336),(5,1323820712592000960),(7,29201927483647080),(8,48006608029069398),(9,116807709934588320),(10,29201927483647080),(11,-214147468213411920),(12,116917505176787829),(13,116807709934588320),(14,155743613246117760),(15,68801101905518922),(16,10397246938224762),(17,1326542220684804),(18,1216746978485295),(20,58403854967294160),(25,104),(27,66718555360231264)]
private def b0wq : List (ℤ × Form) := [(1148854923314864536,AlphaTerminalEasyFourthRowTable.r0.form),(979352308480,AlphaTerminalEasyFourthRowTable.r2.form),(-900831945047916336,AlphaTerminalEasyFourthRowTable.r4.form),(1323820712592000960,AlphaTerminalEasyFourthRowTable.r5.form),(29201927483647080,AlphaTerminalEasyFourthRowTable.r7.form),(48006608029069398,AlphaTerminalEasyFourthRowTable.r8.form),(116807709934588320,AlphaTerminalEasyFourthRowTable.r9.form),(29201927483647080,AlphaTerminalEasyFourthRowTable.r10.form),(-214147468213411920,AlphaTerminalEasyFourthRowTable.r11.form),(116917505176787829,AlphaTerminalEasyFourthRowTable.r12.form),(116807709934588320,AlphaTerminalEasyFourthRowTable.r13.form),(155743613246117760,AlphaTerminalEasyFourthRowTable.r14.form),(68801101905518922,AlphaTerminalEasyFourthRowTable.r15.form),(10397246938224762,AlphaTerminalEasyFourthRowTable.r16.form),(1326542220684804,AlphaTerminalEasyFourthRowTable.r17.form),(1216746978485295,AlphaTerminalEasyFourthRowTable.r18.form),(58403854967294160,AlphaTerminalEasyFourthRowTable.r20.form),(104,AlphaTerminalEasyFourthRowTable.r25.form),(66718555360231264,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 336839126981251177138 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(0,1148854923314864536),(2,979352308480),(4,-900831945047916336),(5,1323820712592000960),(7,29201927483647080),(8,48006608029069398),(9,175211564901882480),(11,-214147468213411920),(12,116917505176787829),(13,116807709934588320),(14,155743613246117760),(15,68801101905518922),(16,10397246938224762),(17,1326542220684804),(18,1216746978485295),(21,29201927483647080),(25,104),(27,66718555360231264)]
private def b0wq : List (ℤ × Form) := [(1148854923314864536,AlphaTerminalEasyFourthRowTable.r0.form),(979352308480,AlphaTerminalEasyFourthRowTable.r2.form),(-900831945047916336,AlphaTerminalEasyFourthRowTable.r4.form),(1323820712592000960,AlphaTerminalEasyFourthRowTable.r5.form),(29201927483647080,AlphaTerminalEasyFourthRowTable.r7.form),(48006608029069398,AlphaTerminalEasyFourthRowTable.r8.form),(175211564901882480,AlphaTerminalEasyFourthRowTable.r9.form),(-214147468213411920,AlphaTerminalEasyFourthRowTable.r11.form),(116917505176787829,AlphaTerminalEasyFourthRowTable.r12.form),(116807709934588320,AlphaTerminalEasyFourthRowTable.r13.form),(155743613246117760,AlphaTerminalEasyFourthRowTable.r14.form),(68801101905518922,AlphaTerminalEasyFourthRowTable.r15.form),(10397246938224762,AlphaTerminalEasyFourthRowTable.r16.form),(1326542220684804,AlphaTerminalEasyFourthRowTable.r17.form),(1216746978485295,AlphaTerminalEasyFourthRowTable.r18.form),(29201927483647080,AlphaTerminalEasyFourthRowTable.r21.form),(104,AlphaTerminalEasyFourthRowTable.r25.form),(66718555360231264,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 336839126981251177138 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(0,2297712847087586208),(2,3786699770880),(4,-1801663708126973600),(5,2647736665918531520),(7,58405955865849960),(8,96024793746303080),(9,233623823463399840),(10,58405955865849960),(11,-428310343016233040),(12,233827174029216465),(13,233623823463399840),(14,311498431284533120),(15,137599029717096760),(16,20787117985396840),(17,2636932060227040),(18,2433581494410415),(20,116811911731699920),(26,208),(27,133419261796798048)]
private def b0wq : List (ℤ × Form) := [(2297712847087586208,AlphaTerminalEasyFourthRowTable.r0.form),(3786699770880,AlphaTerminalEasyFourthRowTable.r2.form),(-1801663708126973600,AlphaTerminalEasyFourthRowTable.r4.form),(2647736665918531520,AlphaTerminalEasyFourthRowTable.r5.form),(58405955865849960,AlphaTerminalEasyFourthRowTable.r7.form),(96024793746303080,AlphaTerminalEasyFourthRowTable.r8.form),(233623823463399840,AlphaTerminalEasyFourthRowTable.r9.form),(58405955865849960,AlphaTerminalEasyFourthRowTable.r10.form),(-428310343016233040,AlphaTerminalEasyFourthRowTable.r11.form),(233827174029216465,AlphaTerminalEasyFourthRowTable.r12.form),(233623823463399840,AlphaTerminalEasyFourthRowTable.r13.form),(311498431284533120,AlphaTerminalEasyFourthRowTable.r14.form),(137599029717096760,AlphaTerminalEasyFourthRowTable.r15.form),(20787117985396840,AlphaTerminalEasyFourthRowTable.r16.form),(2636932060227040,AlphaTerminalEasyFourthRowTable.r17.form),(2433581494410415,AlphaTerminalEasyFourthRowTable.r18.form),(116811911731699920,AlphaTerminalEasyFourthRowTable.r20.form),(208,AlphaTerminalEasyFourthRowTable.r26.form),(133419261796798048,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 687341612708294182304 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(0,2297712847087586208),(2,3786699770880),(4,-1801663708126973600),(5,2647736665918531520),(7,58405955865849960),(8,96024793746303080),(9,350435735195099760),(11,-428310343016233040),(12,233827174029216465),(13,233623823463399840),(14,311498431284533120),(15,137599029717096760),(16,20787117985396840),(17,2636932060227040),(18,2433581494410415),(21,58405955865849960),(26,208),(27,133419261796798048)]
private def b0wq : List (ℤ × Form) := [(2297712847087586208,AlphaTerminalEasyFourthRowTable.r0.form),(3786699770880,AlphaTerminalEasyFourthRowTable.r2.form),(-1801663708126973600,AlphaTerminalEasyFourthRowTable.r4.form),(2647736665918531520,AlphaTerminalEasyFourthRowTable.r5.form),(58405955865849960,AlphaTerminalEasyFourthRowTable.r7.form),(96024793746303080,AlphaTerminalEasyFourthRowTable.r8.form),(350435735195099760,AlphaTerminalEasyFourthRowTable.r9.form),(-428310343016233040,AlphaTerminalEasyFourthRowTable.r11.form),(233827174029216465,AlphaTerminalEasyFourthRowTable.r12.form),(233623823463399840,AlphaTerminalEasyFourthRowTable.r13.form),(311498431284533120,AlphaTerminalEasyFourthRowTable.r14.form),(137599029717096760,AlphaTerminalEasyFourthRowTable.r15.form),(20787117985396840,AlphaTerminalEasyFourthRowTable.r16.form),(2636932060227040,AlphaTerminalEasyFourthRowTable.r17.form),(2433581494410415,AlphaTerminalEasyFourthRowTable.r18.form),(58405955865849960,AlphaTerminalEasyFourthRowTable.r21.form),(208,AlphaTerminalEasyFourthRowTable.r26.form),(133419261796798048,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 687341612708294182304 x hx h (by decide)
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (36773 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433613 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (x 3)) ≤ (((((x 10) / (2 : ℚ)) - ((x 17) + (x 19))) + (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 3)) + ((-1 : ℚ) * (x 5)) + ((-5 : ℚ) * (x 6))) / (2 : ℚ))) + ((3 : ℚ) * (((((x 17) + (x 19)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) + ((6 : ℚ) * (x 3)) + ((-1 : ℚ) * (x 5)) + ((-5 : ℚ) * (x 6))) / (2 : ℚ))) + (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (x 3))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalEasyFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((210927319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate22 (x : ℕ → ℚ) : Prop := (((216170194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalEasyFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(23883137167532067343652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalEasyFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(23883103459339244295738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalEasyFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(47766274311180953965270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalEasyFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(47766206894795307869442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
