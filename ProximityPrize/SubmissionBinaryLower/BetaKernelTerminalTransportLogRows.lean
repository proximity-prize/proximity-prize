import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportLog
section Merged_BetaKernelTerminalTransportLog
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportLogRowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r0 : Row := ⟨(n 0 z (n 0 (n (-1) z z) z)), .le⟩
def r1 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) z), .le⟩
def r2 : Row := ⟨(n 0 z (n 0 z (n (-1) z z))), .le⟩
def r3 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) z) z), .le⟩
def r4 : Row := ⟨(n (-44620) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433453) (n 1 (n 2 z z) z) z), .lt⟩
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
def r19 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r20 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 2 z z) z) (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 z z)) (n 0 (n 0 (n 4 z z) z) (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r23 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r24 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r25 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r26 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end TerminalTransportLogRowTable
namespace terminalTransportLog
open TerminalTransportLogRowTable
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
private def b0w : Weights := [(2,38400),(4,1200),(6,-4400),(7,2200),(8,300),(10,500),(11,200),(12,100),(13,-600),(14,775),(15,500),(16,400),(17,100),(18,25),(19,4),(20,200)]
private def b0wq : List (ℤ × Form) := [(38400,TerminalTransportLogRowTable.r2.form),(1200,TerminalTransportLogRowTable.r4.form),(-4400,TerminalTransportLogRowTable.r6.form),(2200,TerminalTransportLogRowTable.r7.form),(300,TerminalTransportLogRowTable.r8.form),(500,TerminalTransportLogRowTable.r10.form),(200,TerminalTransportLogRowTable.r11.form),(100,TerminalTransportLogRowTable.r12.form),(-600,TerminalTransportLogRowTable.r13.form),(775,TerminalTransportLogRowTable.r14.form),(500,TerminalTransportLogRowTable.r15.form),(400,TerminalTransportLogRowTable.r16.form),(100,TerminalTransportLogRowTable.r17.form),(25,TerminalTransportLogRowTable.r18.form),(4,TerminalTransportLogRowTable.r19.form),(200,TerminalTransportLogRowTable.r20.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 312862396 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(2,38400),(4,1200),(6,-4400),(7,2200),(8,300),(9,200),(10,500),(11,200),(13,-600),(14,775),(15,500),(16,400),(17,100),(18,25),(19,4),(21,100)]
private def b1wq : List (ℤ × Form) := [(38400,TerminalTransportLogRowTable.r2.form),(1200,TerminalTransportLogRowTable.r4.form),(-4400,TerminalTransportLogRowTable.r6.form),(2200,TerminalTransportLogRowTable.r7.form),(300,TerminalTransportLogRowTable.r8.form),(200,TerminalTransportLogRowTable.r9.form),(500,TerminalTransportLogRowTable.r10.form),(200,TerminalTransportLogRowTable.r11.form),(-600,TerminalTransportLogRowTable.r13.form),(775,TerminalTransportLogRowTable.r14.form),(500,TerminalTransportLogRowTable.r15.form),(400,TerminalTransportLogRowTable.r16.form),(100,TerminalTransportLogRowTable.r17.form),(25,TerminalTransportLogRowTable.r18.form),(4,TerminalTransportLogRowTable.r19.form),(100,TerminalTransportLogRowTable.r21.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 312862396 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(2,307136),(4,9616),(5,32),(6,-35088),(7,17544),(8,2388),(10,3980),(11,1592),(12,796),(13,-4776),(14,6169),(15,3980),(16,3184),(17,796),(18,199),(20,1592),(22,32)]
private def b2wq : List (ℤ × Form) := [(307136,TerminalTransportLogRowTable.r2.form),(9616,TerminalTransportLogRowTable.r4.form),(32,TerminalTransportLogRowTable.r5.form),(-35088,TerminalTransportLogRowTable.r6.form),(17544,TerminalTransportLogRowTable.r7.form),(2388,TerminalTransportLogRowTable.r8.form),(3980,TerminalTransportLogRowTable.r10.form),(1592,TerminalTransportLogRowTable.r11.form),(796,TerminalTransportLogRowTable.r12.form),(-4776,TerminalTransportLogRowTable.r13.form),(6169,TerminalTransportLogRowTable.r14.form),(3980,TerminalTransportLogRowTable.r15.form),(3184,TerminalTransportLogRowTable.r16.form),(796,TerminalTransportLogRowTable.r17.form),(199,TerminalTransportLogRowTable.r18.form),(1592,TerminalTransportLogRowTable.r20.form),(32,TerminalTransportLogRowTable.r22.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 2502341176 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(2,307136),(4,9616),(5,32),(6,-35088),(7,17544),(8,2388),(9,1592),(10,3980),(11,1592),(13,-4776),(14,6169),(15,3980),(16,3184),(17,796),(18,199),(21,796),(22,32)]
private def b3wq : List (ℤ × Form) := [(307136,TerminalTransportLogRowTable.r2.form),(9616,TerminalTransportLogRowTable.r4.form),(32,TerminalTransportLogRowTable.r5.form),(-35088,TerminalTransportLogRowTable.r6.form),(17544,TerminalTransportLogRowTable.r7.form),(2388,TerminalTransportLogRowTable.r8.form),(1592,TerminalTransportLogRowTable.r9.form),(3980,TerminalTransportLogRowTable.r10.form),(1592,TerminalTransportLogRowTable.r11.form),(-4776,TerminalTransportLogRowTable.r13.form),(6169,TerminalTransportLogRowTable.r14.form),(3980,TerminalTransportLogRowTable.r15.form),(3184,TerminalTransportLogRowTable.r16.form),(796,TerminalTransportLogRowTable.r17.form),(199,TerminalTransportLogRowTable.r18.form),(796,TerminalTransportLogRowTable.r21.form),(32,TerminalTransportLogRowTable.r22.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 2502341176 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(0,3860629251503268168),(1,249852465188882568),(2,845667238583497032),(3,480091950464735392),(5,-2640480935577653256),(8,360065582124225444),(10,600109303540375740),(11,240043721416150296),(12,120021860708075148),(13,-720131164248450888),(14,930169420487582397),(15,600109303540375740),(16,480087442832300592),(17,120021860708075148),(18,30005465177018787),(20,240043721416150296),(23,22)]
private def b4wq : List (ℤ × Form) := [(3860629251503268168,TerminalTransportLogRowTable.r0.form),(249852465188882568,TerminalTransportLogRowTable.r1.form),(845667238583497032,TerminalTransportLogRowTable.r2.form),(480091950464735392,TerminalTransportLogRowTable.r3.form),(-2640480935577653256,TerminalTransportLogRowTable.r5.form),(360065582124225444,TerminalTransportLogRowTable.r8.form),(600109303540375740,TerminalTransportLogRowTable.r10.form),(240043721416150296,TerminalTransportLogRowTable.r11.form),(120021860708075148,TerminalTransportLogRowTable.r12.form),(-720131164248450888,TerminalTransportLogRowTable.r13.form),(930169420487582397,TerminalTransportLogRowTable.r14.form),(600109303540375740,TerminalTransportLogRowTable.r15.form),(480087442832300592,TerminalTransportLogRowTable.r16.form),(120021860708075148,TerminalTransportLogRowTable.r17.form),(30005465177018787,TerminalTransportLogRowTable.r18.form),(240043721416150296,TerminalTransportLogRowTable.r20.form),(22,TerminalTransportLogRowTable.r23.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 2280678587615866396984 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(0,3860629251503268168),(1,249852465188882568),(2,845667238583497032),(3,480091950464735392),(5,-2640480935577653256),(8,360065582124225444),(9,240043721416150296),(10,600109303540375740),(11,240043721416150296),(13,-720131164248450888),(14,930169420487582397),(15,600109303540375740),(16,480087442832300592),(17,120021860708075148),(18,30005465177018787),(21,120021860708075148),(23,22)]
private def b5wq : List (ℤ × Form) := [(3860629251503268168,TerminalTransportLogRowTable.r0.form),(249852465188882568,TerminalTransportLogRowTable.r1.form),(845667238583497032,TerminalTransportLogRowTable.r2.form),(480091950464735392,TerminalTransportLogRowTable.r3.form),(-2640480935577653256,TerminalTransportLogRowTable.r5.form),(360065582124225444,TerminalTransportLogRowTable.r8.form),(240043721416150296,TerminalTransportLogRowTable.r9.form),(600109303540375740,TerminalTransportLogRowTable.r10.form),(240043721416150296,TerminalTransportLogRowTable.r11.form),(-720131164248450888,TerminalTransportLogRowTable.r13.form),(930169420487582397,TerminalTransportLogRowTable.r14.form),(600109303540375740,TerminalTransportLogRowTable.r15.form),(480087442832300592,TerminalTransportLogRowTable.r16.form),(120021860708075148,TerminalTransportLogRowTable.r17.form),(30005465177018787,TerminalTransportLogRowTable.r18.form),(120021860708075148,TerminalTransportLogRowTable.r21.form),(22,TerminalTransportLogRowTable.r23.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 2280678587615866396984 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(0,15442536852189820416),(1,999430698700655616),(2,3383850298781052112),(3,1920388576560740272),(5,-10561923017049876296),(8,1440262229597710404),(10,2400437049329517340),(11,960174819731806936),(12,480087409865903468),(13,-2880524459195420808),(14,3720677426460751877),(15,2400437049329517340),(16,1920349639463613872),(17,480087409865903468),(18,120021852466475867),(20,960174819731806936),(24,88)]
private def b6wq : List (ℤ × Form) := [(15442536852189820416,TerminalTransportLogRowTable.r0.form),(999430698700655616,TerminalTransportLogRowTable.r1.form),(3383850298781052112,TerminalTransportLogRowTable.r2.form),(1920388576560740272,TerminalTransportLogRowTable.r3.form),(-10561923017049876296,TerminalTransportLogRowTable.r5.form),(1440262229597710404,TerminalTransportLogRowTable.r8.form),(2400437049329517340,TerminalTransportLogRowTable.r10.form),(960174819731806936,TerminalTransportLogRowTable.r11.form),(480087409865903468,TerminalTransportLogRowTable.r12.form),(-2880524459195420808,TerminalTransportLogRowTable.r13.form),(3720677426460751877,TerminalTransportLogRowTable.r14.form),(2400437049329517340,TerminalTransportLogRowTable.r15.form),(1920349639463613872,TerminalTransportLogRowTable.r16.form),(480087409865903468,TerminalTransportLogRowTable.r17.form),(120021852466475867,TerminalTransportLogRowTable.r18.form),(960174819731806936,TerminalTransportLogRowTable.r20.form),(88,TerminalTransportLogRowTable.r24.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 9378236339837547303888 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(0,15442536852189820416),(1,999430698700655616),(2,3383850298781052112),(3,1920388576560740272),(5,-10561923017049876296),(8,1440262229597710404),(9,960174819731806936),(10,2400437049329517340),(11,960174819731806936),(13,-2880524459195420808),(14,3720677426460751877),(15,2400437049329517340),(16,1920349639463613872),(17,480087409865903468),(18,120021852466475867),(21,480087409865903468),(24,88)]
private def b7wq : List (ℤ × Form) := [(15442536852189820416,TerminalTransportLogRowTable.r0.form),(999430698700655616,TerminalTransportLogRowTable.r1.form),(3383850298781052112,TerminalTransportLogRowTable.r2.form),(1920388576560740272,TerminalTransportLogRowTable.r3.form),(-10561923017049876296,TerminalTransportLogRowTable.r5.form),(1440262229597710404,TerminalTransportLogRowTable.r8.form),(960174819731806936,TerminalTransportLogRowTable.r9.form),(2400437049329517340,TerminalTransportLogRowTable.r10.form),(960174819731806936,TerminalTransportLogRowTable.r11.form),(-2880524459195420808,TerminalTransportLogRowTable.r13.form),(3720677426460751877,TerminalTransportLogRowTable.r14.form),(2400437049329517340,TerminalTransportLogRowTable.r15.form),(1920349639463613872,TerminalTransportLogRowTable.r16.form),(480087409865903468,TerminalTransportLogRowTable.r17.form),(120021852466475867,TerminalTransportLogRowTable.r18.form),(480087409865903468,TerminalTransportLogRowTable.r21.form),(88,TerminalTransportLogRowTable.r24.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 9378236339837547303888 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(0,30885034001731090592),(1,1998819720844824992),(2,6765337906412787984),(3,3840735602437634704),(5,-21123847477579859672),(8,2880524656033617228),(10,4800874426722695380),(11,1920349770689078152),(12,960174885344539076),(13,-5761049312067234456),(14,7441355361420177839),(15,4800874426722695380),(16,3840699541378156304),(17,960174885344539076),(18,240043721336134769),(20,1920349770689078152),(25,88)]
private def b8wq : List (ℤ × Form) := [(30885034001731090592,TerminalTransportLogRowTable.r0.form),(1998819720844824992,TerminalTransportLogRowTable.r1.form),(6765337906412787984,TerminalTransportLogRowTable.r2.form),(3840735602437634704,TerminalTransportLogRowTable.r3.form),(-21123847477579859672,TerminalTransportLogRowTable.r5.form),(2880524656033617228,TerminalTransportLogRowTable.r8.form),(4800874426722695380,TerminalTransportLogRowTable.r10.form),(1920349770689078152,TerminalTransportLogRowTable.r11.form),(960174885344539076,TerminalTransportLogRowTable.r12.form),(-5761049312067234456,TerminalTransportLogRowTable.r13.form),(7441355361420177839,TerminalTransportLogRowTable.r14.form),(4800874426722695380,TerminalTransportLogRowTable.r15.form),(3840699541378156304,TerminalTransportLogRowTable.r16.form),(960174885344539076,TerminalTransportLogRowTable.r17.form),(240043721336134769,TerminalTransportLogRowTable.r18.form),(1920349770689078152,TerminalTransportLogRowTable.r20.form),(88,TerminalTransportLogRowTable.r25.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 18245428694612973244656 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(0,30885034001731090592),(1,1998819720844824992),(2,6765337906412787984),(3,3840735602437634704),(5,-21123847477579859672),(8,2880524656033617228),(9,1920349770689078152),(10,4800874426722695380),(11,1920349770689078152),(13,-5761049312067234456),(14,7441355361420177839),(15,4800874426722695380),(16,3840699541378156304),(17,960174885344539076),(18,240043721336134769),(21,960174885344539076),(25,88)]
private def b9wq : List (ℤ × Form) := [(30885034001731090592,TerminalTransportLogRowTable.r0.form),(1998819720844824992,TerminalTransportLogRowTable.r1.form),(6765337906412787984,TerminalTransportLogRowTable.r2.form),(3840735602437634704,TerminalTransportLogRowTable.r3.form),(-21123847477579859672,TerminalTransportLogRowTable.r5.form),(2880524656033617228,TerminalTransportLogRowTable.r8.form),(1920349770689078152,TerminalTransportLogRowTable.r9.form),(4800874426722695380,TerminalTransportLogRowTable.r10.form),(1920349770689078152,TerminalTransportLogRowTable.r11.form),(-5761049312067234456,TerminalTransportLogRowTable.r13.form),(7441355361420177839,TerminalTransportLogRowTable.r14.form),(4800874426722695380,TerminalTransportLogRowTable.r15.form),(3840699541378156304,TerminalTransportLogRowTable.r16.form),(960174885344539076,TerminalTransportLogRowTable.r17.form),(240043721336134769,TerminalTransportLogRowTable.r18.form),(960174885344539076,TerminalTransportLogRowTable.r21.form),(88,TerminalTransportLogRowTable.r25.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 18245428694612973244656 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(0,30885073694084586080),(1,1998861396735075680),(2,6767700595306915952),(3,3840777151841232112),(5,-21123846027058386216),(8,2880524458235234484),(10,4800874097058724140),(11,1920349638823489656),(12,960174819411744828),(13,-5761048916470468968),(14,7441354850441022417),(15,4800874097058724140),(16,3840699277646979312),(17,960174819411744828),(18,240043704852936207),(20,1920349638823489656),(26,88)]
private def b10wq : List (ℤ × Form) := [(30885073694084586080,TerminalTransportLogRowTable.r0.form),(1998861396735075680,TerminalTransportLogRowTable.r1.form),(6767700595306915952,TerminalTransportLogRowTable.r2.form),(3840777151841232112,TerminalTransportLogRowTable.r3.form),(-21123846027058386216,TerminalTransportLogRowTable.r5.form),(2880524458235234484,TerminalTransportLogRowTable.r8.form),(4800874097058724140,TerminalTransportLogRowTable.r10.form),(1920349638823489656,TerminalTransportLogRowTable.r11.form),(960174819411744828,TerminalTransportLogRowTable.r12.form),(-5761048916470468968,TerminalTransportLogRowTable.r13.form),(7441354850441022417,TerminalTransportLogRowTable.r14.form),(4800874097058724140,TerminalTransportLogRowTable.r15.form),(3840699277646979312,TerminalTransportLogRowTable.r16.form),(960174819411744828,TerminalTransportLogRowTable.r17.form),(240043704852936207,TerminalTransportLogRowTable.r18.form),(1920349638823489656,TerminalTransportLogRowTable.r20.form),(88,TerminalTransportLogRowTable.r26.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 18756472673361136676560 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(0,30885073694084586080),(1,1998861396735075680),(2,6767700595306915952),(3,3840777151841232112),(5,-21123846027058386216),(8,2880524458235234484),(9,1920349638823489656),(10,4800874097058724140),(11,1920349638823489656),(13,-5761048916470468968),(14,7441354850441022417),(15,4800874097058724140),(16,3840699277646979312),(17,960174819411744828),(18,240043704852936207),(21,960174819411744828),(26,88)]
private def b11wq : List (ℤ × Form) := [(30885073694084586080,TerminalTransportLogRowTable.r0.form),(1998861396735075680,TerminalTransportLogRowTable.r1.form),(6767700595306915952,TerminalTransportLogRowTable.r2.form),(3840777151841232112,TerminalTransportLogRowTable.r3.form),(-21123846027058386216,TerminalTransportLogRowTable.r5.form),(2880524458235234484,TerminalTransportLogRowTable.r8.form),(1920349638823489656,TerminalTransportLogRowTable.r9.form),(4800874097058724140,TerminalTransportLogRowTable.r10.form),(1920349638823489656,TerminalTransportLogRowTable.r11.form),(-5761048916470468968,TerminalTransportLogRowTable.r13.form),(7441354850441022417,TerminalTransportLogRowTable.r14.form),(4800874097058724140,TerminalTransportLogRowTable.r15.form),(3840699277646979312,TerminalTransportLogRowTable.r16.form),(960174819411744828,TerminalTransportLogRowTable.r17.form),(240043704852936207,TerminalTransportLogRowTable.r18.form),(960174819411744828,TerminalTransportLogRowTable.r21.form),(88,TerminalTransportLogRowTable.r26.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 18756472673361136676560 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
end terminalTransportLog
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportLog

-- merged module BetaKernelTerminalTransportLogRows
section Merged_BetaKernelTerminalTransportLogRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog
open TerminalTransportLogRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportLog.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportLog.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportLog.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportLog.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportLog.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportLog.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportLog.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportLog.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportLog.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportLog.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportLog.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportLog.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportLog.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportLog.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportLog.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportLog.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportLog.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportLog.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * ((x 17) + (x 19))) - (((x 10) / (2 : ℚ)) - (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10)))) + (x 7) + ((7 : ℚ) * (x 6)) + ((-7 : ℚ) * (x 5)) + ((-7 : ℚ) * (x 4))) ≤ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportLog.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportLog.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportLog.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 18)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportLog.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportLog.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportLog.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportLog.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportLog.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportLog.Holds x 26 := by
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
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate19 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx h
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate22 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx p
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate22 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate22 x hx p
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate23 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx p
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate23 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate23 x hx p
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate24 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx p
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate24 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate24 x hx p
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate25 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate25 x hx p
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate25 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate25 x hx p
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate26 x) (h : Predicate20 x) : False := by
  apply BetaKernel.terminalTransportLog.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate26 x hx p
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i)
    (p : Predicate26 x) (h : Predicate21 x) : False := by
  apply BetaKernel.terminalTransportLog.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportLog.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx h
  · exact predicate26 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportLog.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportLog.Holds x i.val by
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportLog

end Merged_BetaKernelTerminalTransportLogRows
