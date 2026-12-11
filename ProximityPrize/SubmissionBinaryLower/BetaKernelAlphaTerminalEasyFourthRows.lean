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
def r3 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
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
def r18 : Row := ⟨(n 5242880 (n 0 (n (-27) (n 0 (n (-2) z z) z) (n (-3) (n (-2) z z) z)) (n 4 (n 0 (n (-4) z z) z) (n 3 z z))) (n 0 z (n 23 (n (-6) (n 2 z z) z) (n (-2) z z)))), .le⟩
def r19 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r23 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r24 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r25 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r26 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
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
private def b0w : Weights := [(1,110400),(3,4400),(5,-4400),(6,7600),(7,200),(8,400),(9,1000),(10,200),(11,-1600),(12,800),(13,1000),(14,1200),(15,600),(18,400),(19,11),(20,400),(27,1600)]
private def b0wq : List (ℤ × Form) := [(110400,AlphaTerminalEasyFourthRowTable.r1.form),(4400,AlphaTerminalEasyFourthRowTable.r3.form),(-4400,AlphaTerminalEasyFourthRowTable.r5.form),(7600,AlphaTerminalEasyFourthRowTable.r6.form),(200,AlphaTerminalEasyFourthRowTable.r7.form),(400,AlphaTerminalEasyFourthRowTable.r8.form),(1000,AlphaTerminalEasyFourthRowTable.r9.form),(200,AlphaTerminalEasyFourthRowTable.r10.form),(-1600,AlphaTerminalEasyFourthRowTable.r11.form),(800,AlphaTerminalEasyFourthRowTable.r12.form),(1000,AlphaTerminalEasyFourthRowTable.r13.form),(1200,AlphaTerminalEasyFourthRowTable.r14.form),(600,AlphaTerminalEasyFourthRowTable.r15.form),(400,AlphaTerminalEasyFourthRowTable.r18.form),(11,AlphaTerminalEasyFourthRowTable.r19.form),(400,AlphaTerminalEasyFourthRowTable.r20.form),(1600,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 578532839 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(1,110400),(3,4400),(5,-4400),(6,7600),(7,200),(8,400),(9,1400),(11,-1600),(12,800),(13,1000),(14,1200),(15,600),(18,400),(19,11),(21,200),(27,1600)]
private def b1wq : List (ℤ × Form) := [(110400,AlphaTerminalEasyFourthRowTable.r1.form),(4400,AlphaTerminalEasyFourthRowTable.r3.form),(-4400,AlphaTerminalEasyFourthRowTable.r5.form),(7600,AlphaTerminalEasyFourthRowTable.r6.form),(200,AlphaTerminalEasyFourthRowTable.r7.form),(400,AlphaTerminalEasyFourthRowTable.r8.form),(1400,AlphaTerminalEasyFourthRowTable.r9.form),(-1600,AlphaTerminalEasyFourthRowTable.r11.form),(800,AlphaTerminalEasyFourthRowTable.r12.form),(1000,AlphaTerminalEasyFourthRowTable.r13.form),(1200,AlphaTerminalEasyFourthRowTable.r14.form),(600,AlphaTerminalEasyFourthRowTable.r15.form),(400,AlphaTerminalEasyFourthRowTable.r18.form),(11,AlphaTerminalEasyFourthRowTable.r19.form),(200,AlphaTerminalEasyFourthRowTable.r21.form),(1600,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 578532839 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(1,110354),(3,4400),(4,11),(5,-4400),(6,7573),(7,199),(8,398),(9,995),(10,199),(11,-1592),(12,796),(13,995),(14,1194),(15,597),(18,398),(20,398),(22,11),(27,1592)]
private def b2wq : List (ℤ × Form) := [(110354,AlphaTerminalEasyFourthRowTable.r1.form),(4400,AlphaTerminalEasyFourthRowTable.r3.form),(11,AlphaTerminalEasyFourthRowTable.r4.form),(-4400,AlphaTerminalEasyFourthRowTable.r5.form),(7573,AlphaTerminalEasyFourthRowTable.r6.form),(199,AlphaTerminalEasyFourthRowTable.r7.form),(398,AlphaTerminalEasyFourthRowTable.r8.form),(995,AlphaTerminalEasyFourthRowTable.r9.form),(199,AlphaTerminalEasyFourthRowTable.r10.form),(-1592,AlphaTerminalEasyFourthRowTable.r11.form),(796,AlphaTerminalEasyFourthRowTable.r12.form),(995,AlphaTerminalEasyFourthRowTable.r13.form),(1194,AlphaTerminalEasyFourthRowTable.r14.form),(597,AlphaTerminalEasyFourthRowTable.r15.form),(398,AlphaTerminalEasyFourthRowTable.r18.form),(398,AlphaTerminalEasyFourthRowTable.r20.form),(11,AlphaTerminalEasyFourthRowTable.r22.form),(1592,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 579750223 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(1,110354),(3,4400),(4,11),(5,-4400),(6,7573),(7,199),(8,398),(9,1393),(11,-1592),(12,796),(13,995),(14,1194),(15,597),(18,398),(21,199),(22,11),(27,1592)]
private def b3wq : List (ℤ × Form) := [(110354,AlphaTerminalEasyFourthRowTable.r1.form),(4400,AlphaTerminalEasyFourthRowTable.r3.form),(11,AlphaTerminalEasyFourthRowTable.r4.form),(-4400,AlphaTerminalEasyFourthRowTable.r5.form),(7573,AlphaTerminalEasyFourthRowTable.r6.form),(199,AlphaTerminalEasyFourthRowTable.r7.form),(398,AlphaTerminalEasyFourthRowTable.r8.form),(1393,AlphaTerminalEasyFourthRowTable.r9.form),(-1592,AlphaTerminalEasyFourthRowTable.r11.form),(796,AlphaTerminalEasyFourthRowTable.r12.form),(995,AlphaTerminalEasyFourthRowTable.r13.form),(1194,AlphaTerminalEasyFourthRowTable.r14.form),(597,AlphaTerminalEasyFourthRowTable.r15.form),(398,AlphaTerminalEasyFourthRowTable.r18.form),(199,AlphaTerminalEasyFourthRowTable.r21.form),(11,AlphaTerminalEasyFourthRowTable.r22.form),(1592,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 579750223 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(0,2995936382484610728),(1,588504961576204080),(2,3892955284600),(4,-2280415353453427812),(5,3240590239118028996),(7,60010930354037574),(8,120021860708075148),(9,300054651770187870),(10,60010930354037574),(11,-480087442832300592),(12,240043721416150296),(13,300054651770187870),(14,360065582124225444),(15,180032791062112722),(18,120021860708075148),(20,120021860708075148),(23,19),(27,357625691681760120)]
private def b4wq : List (ℤ × Form) := [(2995936382484610728,AlphaTerminalEasyFourthRowTable.r0.form),(588504961576204080,AlphaTerminalEasyFourthRowTable.r1.form),(3892955284600,AlphaTerminalEasyFourthRowTable.r2.form),(-2280415353453427812,AlphaTerminalEasyFourthRowTable.r4.form),(3240590239118028996,AlphaTerminalEasyFourthRowTable.r5.form),(60010930354037574,AlphaTerminalEasyFourthRowTable.r7.form),(120021860708075148,AlphaTerminalEasyFourthRowTable.r8.form),(300054651770187870,AlphaTerminalEasyFourthRowTable.r9.form),(60010930354037574,AlphaTerminalEasyFourthRowTable.r10.form),(-480087442832300592,AlphaTerminalEasyFourthRowTable.r11.form),(240043721416150296,AlphaTerminalEasyFourthRowTable.r12.form),(300054651770187870,AlphaTerminalEasyFourthRowTable.r13.form),(360065582124225444,AlphaTerminalEasyFourthRowTable.r14.form),(180032791062112722,AlphaTerminalEasyFourthRowTable.r15.form),(120021860708075148,AlphaTerminalEasyFourthRowTable.r18.form),(120021860708075148,AlphaTerminalEasyFourthRowTable.r20.form),(19,AlphaTerminalEasyFourthRowTable.r23.form),(357625691681760120,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 6260163883232924063032 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(0,2995936382484610728),(1,588504961576204080),(2,3892955284600),(4,-2280415353453427812),(5,3240590239118028996),(7,60010930354037574),(8,120021860708075148),(9,420076512478263018),(11,-480087442832300592),(12,240043721416150296),(13,300054651770187870),(14,360065582124225444),(15,180032791062112722),(18,120021860708075148),(21,60010930354037574),(23,19),(27,357625691681760120)]
private def b5wq : List (ℤ × Form) := [(2995936382484610728,AlphaTerminalEasyFourthRowTable.r0.form),(588504961576204080,AlphaTerminalEasyFourthRowTable.r1.form),(3892955284600,AlphaTerminalEasyFourthRowTable.r2.form),(-2280415353453427812,AlphaTerminalEasyFourthRowTable.r4.form),(3240590239118028996,AlphaTerminalEasyFourthRowTable.r5.form),(60010930354037574,AlphaTerminalEasyFourthRowTable.r7.form),(120021860708075148,AlphaTerminalEasyFourthRowTable.r8.form),(420076512478263018,AlphaTerminalEasyFourthRowTable.r9.form),(-480087442832300592,AlphaTerminalEasyFourthRowTable.r11.form),(240043721416150296,AlphaTerminalEasyFourthRowTable.r12.form),(300054651770187870,AlphaTerminalEasyFourthRowTable.r13.form),(360065582124225444,AlphaTerminalEasyFourthRowTable.r14.form),(180032791062112722,AlphaTerminalEasyFourthRowTable.r15.form),(120021860708075148,AlphaTerminalEasyFourthRowTable.r18.form),(60010930354037574,AlphaTerminalEasyFourthRowTable.r21.form),(19,AlphaTerminalEasyFourthRowTable.r23.form),(357625691681760120,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 6260163883232924063032 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(0,5991881381361831202),(1,1177520068643784090),(2,16813746486400),(4,-4560830393726082946),(5,6481180033189696818),(7,120021852466475867),(8,240043704932951734),(9,600109262332379335),(10,120021852466475867),(11,-960174819731806936),(12,480087409865903468),(13,600109262332379335),(14,720131114798855202),(15,360065557399427601),(18,240043704932951734),(20,240043704932951734),(24,38),(27,715260362086953338)]
private def b6wq : List (ℤ × Form) := [(5991881381361831202,AlphaTerminalEasyFourthRowTable.r0.form),(1177520068643784090,AlphaTerminalEasyFourthRowTable.r1.form),(16813746486400,AlphaTerminalEasyFourthRowTable.r2.form),(-4560830393726082946,AlphaTerminalEasyFourthRowTable.r4.form),(6481180033189696818,AlphaTerminalEasyFourthRowTable.r5.form),(120021852466475867,AlphaTerminalEasyFourthRowTable.r7.form),(240043704932951734,AlphaTerminalEasyFourthRowTable.r8.form),(600109262332379335,AlphaTerminalEasyFourthRowTable.r9.form),(120021852466475867,AlphaTerminalEasyFourthRowTable.r10.form),(-960174819731806936,AlphaTerminalEasyFourthRowTable.r11.form),(480087409865903468,AlphaTerminalEasyFourthRowTable.r12.form),(600109262332379335,AlphaTerminalEasyFourthRowTable.r13.form),(720131114798855202,AlphaTerminalEasyFourthRowTable.r14.form),(360065557399427601,AlphaTerminalEasyFourthRowTable.r15.form),(240043704932951734,AlphaTerminalEasyFourthRowTable.r18.form),(240043704932951734,AlphaTerminalEasyFourthRowTable.r20.form),(38,AlphaTerminalEasyFourthRowTable.r24.form),(715260362086953338,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 12630666218098039035650 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(0,5991881381361831202),(1,1177520068643784090),(2,16813746486400),(4,-4560830393726082946),(5,6481180033189696818),(7,120021852466475867),(8,240043704932951734),(9,840152967265331069),(11,-960174819731806936),(12,480087409865903468),(13,600109262332379335),(14,720131114798855202),(15,360065557399427601),(18,240043704932951734),(21,120021852466475867),(24,38),(27,715260362086953338)]
private def b7wq : List (ℤ × Form) := [(5991881381361831202,AlphaTerminalEasyFourthRowTable.r0.form),(1177520068643784090,AlphaTerminalEasyFourthRowTable.r1.form),(16813746486400,AlphaTerminalEasyFourthRowTable.r2.form),(-4560830393726082946,AlphaTerminalEasyFourthRowTable.r4.form),(6481180033189696818,AlphaTerminalEasyFourthRowTable.r5.form),(120021852466475867,AlphaTerminalEasyFourthRowTable.r7.form),(240043704932951734,AlphaTerminalEasyFourthRowTable.r8.form),(840152967265331069,AlphaTerminalEasyFourthRowTable.r9.form),(-960174819731806936,AlphaTerminalEasyFourthRowTable.r11.form),(480087409865903468,AlphaTerminalEasyFourthRowTable.r12.form),(600109262332379335,AlphaTerminalEasyFourthRowTable.r13.form),(720131114798855202,AlphaTerminalEasyFourthRowTable.r14.form),(360065557399427601,AlphaTerminalEasyFourthRowTable.r15.form),(240043704932951734,AlphaTerminalEasyFourthRowTable.r18.form),(120021852466475867,AlphaTerminalEasyFourthRowTable.r21.form),(38,AlphaTerminalEasyFourthRowTable.r24.form),(715260362086953338,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 12630666218098039035650 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(0,11983745525943847694),(1,2354019845520112630),(2,15571821138400),(4,-9121661410773121222),(5,12962360952151277526),(7,240043721336134769),(8,480087442672269538),(9,1200218606680673845),(10,240043721336134769),(11,-1920349770689078152),(12,960174885344539076),(13,1200218606680673845),(14,1440262328016808614),(15,720131164008404307),(18,480087442672269538),(20,480087442672269538),(25,38),(27,1430502766250220246)]
private def b8wq : List (ℤ × Form) := [(11983745525943847694,AlphaTerminalEasyFourthRowTable.r0.form),(2354019845520112630,AlphaTerminalEasyFourthRowTable.r1.form),(15571821138400,AlphaTerminalEasyFourthRowTable.r2.form),(-9121661410773121222,AlphaTerminalEasyFourthRowTable.r4.form),(12962360952151277526,AlphaTerminalEasyFourthRowTable.r5.form),(240043721336134769,AlphaTerminalEasyFourthRowTable.r7.form),(480087442672269538,AlphaTerminalEasyFourthRowTable.r8.form),(1200218606680673845,AlphaTerminalEasyFourthRowTable.r9.form),(240043721336134769,AlphaTerminalEasyFourthRowTable.r10.form),(-1920349770689078152,AlphaTerminalEasyFourthRowTable.r11.form),(960174885344539076,AlphaTerminalEasyFourthRowTable.r12.form),(1200218606680673845,AlphaTerminalEasyFourthRowTable.r13.form),(1440262328016808614,AlphaTerminalEasyFourthRowTable.r14.form),(720131164008404307,AlphaTerminalEasyFourthRowTable.r15.form),(480087442672269538,AlphaTerminalEasyFourthRowTable.r18.form),(480087442672269538,AlphaTerminalEasyFourthRowTable.r20.form),(38,AlphaTerminalEasyFourthRowTable.r25.form),(1430502766250220246,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 25040655524484497041190 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(0,11983745525943847694),(1,2354019845520112630),(2,15571821138400),(4,-9121661410773121222),(5,12962360952151277526),(7,240043721336134769),(8,480087442672269538),(9,1680306049352943383),(11,-1920349770689078152),(12,960174885344539076),(13,1200218606680673845),(14,1440262328016808614),(15,720131164008404307),(18,480087442672269538),(21,240043721336134769),(25,38),(27,1430502766250220246)]
private def b9wq : List (ℤ × Form) := [(11983745525943847694,AlphaTerminalEasyFourthRowTable.r0.form),(2354019845520112630,AlphaTerminalEasyFourthRowTable.r1.form),(15571821138400,AlphaTerminalEasyFourthRowTable.r2.form),(-9121661410773121222,AlphaTerminalEasyFourthRowTable.r4.form),(12962360952151277526,AlphaTerminalEasyFourthRowTable.r5.form),(240043721336134769,AlphaTerminalEasyFourthRowTable.r7.form),(480087442672269538,AlphaTerminalEasyFourthRowTable.r8.form),(1680306049352943383,AlphaTerminalEasyFourthRowTable.r9.form),(-1920349770689078152,AlphaTerminalEasyFourthRowTable.r11.form),(960174885344539076,AlphaTerminalEasyFourthRowTable.r12.form),(1200218606680673845,AlphaTerminalEasyFourthRowTable.r13.form),(1440262328016808614,AlphaTerminalEasyFourthRowTable.r14.form),(720131164008404307,AlphaTerminalEasyFourthRowTable.r15.form),(480087442672269538,AlphaTerminalEasyFourthRowTable.r18.form),(240043721336134769,AlphaTerminalEasyFourthRowTable.r21.form),(38,AlphaTerminalEasyFourthRowTable.r25.form),(1430502766250220246,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 25040655524484497041190 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(0,11983762758729067186),(1,2355040136502864490),(2,33627492972800),(4,-9121660784411575866),(5,12962360062058555178),(7,240043704852936207),(8,480087409705872414),(9,1200218524264681035),(10,240043704852936207),(11,-1920349638823489656),(12,960174819411744828),(13,1200218524264681035),(14,1440262229117617242),(15,720131114558808621),(18,480087409705872414),(20,480087409705872414),(26,38),(27,1430520723697086442)]
private def b10wq : List (ℤ × Form) := [(11983762758729067186,AlphaTerminalEasyFourthRowTable.r0.form),(2355040136502864490,AlphaTerminalEasyFourthRowTable.r1.form),(33627492972800,AlphaTerminalEasyFourthRowTable.r2.form),(-9121660784411575866,AlphaTerminalEasyFourthRowTable.r4.form),(12962360062058555178,AlphaTerminalEasyFourthRowTable.r5.form),(240043704852936207,AlphaTerminalEasyFourthRowTable.r7.form),(480087409705872414,AlphaTerminalEasyFourthRowTable.r8.form),(1200218524264681035,AlphaTerminalEasyFourthRowTable.r9.form),(240043704852936207,AlphaTerminalEasyFourthRowTable.r10.form),(-1920349638823489656,AlphaTerminalEasyFourthRowTable.r11.form),(960174819411744828,AlphaTerminalEasyFourthRowTable.r12.form),(1200218524264681035,AlphaTerminalEasyFourthRowTable.r13.form),(1440262229117617242,AlphaTerminalEasyFourthRowTable.r14.form),(720131114558808621,AlphaTerminalEasyFourthRowTable.r15.form),(480087409705872414,AlphaTerminalEasyFourthRowTable.r18.form),(480087409705872414,AlphaTerminalEasyFourthRowTable.r20.form),(38,AlphaTerminalEasyFourthRowTable.r26.form),(1430520723697086442,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 25261332427748878860362 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(0,11983762758729067186),(1,2355040136502864490),(2,33627492972800),(4,-9121660784411575866),(5,12962360062058555178),(7,240043704852936207),(8,480087409705872414),(9,1680305933970553449),(11,-1920349638823489656),(12,960174819411744828),(13,1200218524264681035),(14,1440262229117617242),(15,720131114558808621),(18,480087409705872414),(21,240043704852936207),(26,38),(27,1430520723697086442)]
private def b11wq : List (ℤ × Form) := [(11983762758729067186,AlphaTerminalEasyFourthRowTable.r0.form),(2355040136502864490,AlphaTerminalEasyFourthRowTable.r1.form),(33627492972800,AlphaTerminalEasyFourthRowTable.r2.form),(-9121660784411575866,AlphaTerminalEasyFourthRowTable.r4.form),(12962360062058555178,AlphaTerminalEasyFourthRowTable.r5.form),(240043704852936207,AlphaTerminalEasyFourthRowTable.r7.form),(480087409705872414,AlphaTerminalEasyFourthRowTable.r8.form),(1680305933970553449,AlphaTerminalEasyFourthRowTable.r9.form),(-1920349638823489656,AlphaTerminalEasyFourthRowTable.r11.form),(960174819411744828,AlphaTerminalEasyFourthRowTable.r12.form),(1200218524264681035,AlphaTerminalEasyFourthRowTable.r13.form),(1440262229117617242,AlphaTerminalEasyFourthRowTable.r14.form),(720131114558808621,AlphaTerminalEasyFourthRowTable.r15.form),(480087409705872414,AlphaTerminalEasyFourthRowTable.r18.form),(240043704852936207,AlphaTerminalEasyFourthRowTable.r21.form),(38,AlphaTerminalEasyFourthRowTable.r26.form),(1430520723697086442,AlphaTerminalEasyFourthRowTable.r27.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 25261332427748878860362 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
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
def Predicate3 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def Predicate6 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := (((5242880 : ℚ) + ((-(27 : ℚ)) * (x 3)) + ((4 : ℚ) * (x 5)) + ((23 : ℚ) * (x 6)) + ((-(6 : ℚ)) * (x 10)) + ((-(3 : ℚ)) * (x 11)) + ((3 : ℚ) * (x 13)) + ((-(2 : ℚ)) * (x 14)) + ((-(2 : ℚ)) * (x 15)) + ((-(4 : ℚ)) * (x 17)) + ((2 : ℚ) * (x 18)) + ((-(2 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalEasyFourth.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate22 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalEasyFourth.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalEasyFourth.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalEasyFourth.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalEasyFourth.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
