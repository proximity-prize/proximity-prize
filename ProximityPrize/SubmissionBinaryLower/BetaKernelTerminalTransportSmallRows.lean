import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelTerminalTransportSmall
section Merged_BetaKernelTerminalTransportSmall
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace TerminalTransportSmallRowTable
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
def r18 : Row := ⟨(n 33554432 (n 0 (n 0 (n 0 (n (-3) z z) z) (n (-24) (n (-22) z z) z)) (n (-144) (n 0 (n (-20) z z) z) (n 24 z z))) (n 0 (n (-184) z z) (n 208 (n (-40) (n 8 z z) z) (n (-16) z z)))), .le⟩
def r19 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) z (n 0 (n 0 (n 2 z z) z) z)) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 2 z z)))), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 4 z z)))), .le⟩
def r22 : Row := ⟨(n 1 z (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))), .le⟩
def r23 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) (n (-2) z z)) (n 0 z (n 4 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) z (n 0 (n (-2) (n 4 z z) z) (n 2 z z))) (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r26 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r27 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r28 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r29 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
def r30 : Row := ⟨(n 25165824 (n 0 (n 0 (n 0 (n (-9) z z) z) (n (-24) (n (-1) z z) z)) (n (-96) (n 0 (n (-19) z z) z) (n 24 z z))) (n 0 (n (-134) z z) (n 126 (n (-24) z z) z))), .le⟩
def r31 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)), .le⟩
def r32 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r33 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
end TerminalTransportSmallRowTable
namespace terminalTransportSmall
open TerminalTransportSmallRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,30,31,32].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,30,31,33].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,22,30,31,32].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,22,30,31,33].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,20,23,30,31,32].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,20,23,30,31,33].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,21,24,30,31,32].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,21,24,30,31,33].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [19,22,24,30,31,32].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [19,22,24,30,31,33].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [19,23,24,30,31,32].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [19,23,24,30,31,33].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [20,21,25,30,31,32].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [20,21,25,30,31,33].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [20,22,25,30,31,32].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [20,22,25,30,31,33].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [20,23,25,30,31,32].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [20,23,25,30,31,33].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [21,24,25,30,31,32].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [21,24,25,30,31,33].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [22,24,25,30,31,32].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [22,24,25,30,31,33].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [23,24,25,30,31,32].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [23,24,25,30,31,33].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,26,30,31,32].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,21,26,30,31,33].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,22,26,30,31,32].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [20,22,26,30,31,33].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [20,23,26,30,31,32].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [20,23,26,30,31,33].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [21,24,26,30,31,32].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [21,24,26,30,31,33].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [22,24,26,30,31,32].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [22,24,26,30,31,33].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [23,24,26,30,31,32].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [23,24,26,30,31,33].contains i
def active36 (i : ℕ) : Bool := (i < 19) || [20,21,27,30,31,32].contains i
def active37 (i : ℕ) : Bool := (i < 19) || [20,21,27,30,31,33].contains i
def active38 (i : ℕ) : Bool := (i < 19) || [20,22,27,30,31,32].contains i
def active39 (i : ℕ) : Bool := (i < 19) || [20,22,27,30,31,33].contains i
def active40 (i : ℕ) : Bool := (i < 19) || [20,23,27,30,31,32].contains i
def active41 (i : ℕ) : Bool := (i < 19) || [20,23,27,30,31,33].contains i
def active42 (i : ℕ) : Bool := (i < 19) || [21,24,27,30,31,32].contains i
def active43 (i : ℕ) : Bool := (i < 19) || [21,24,27,30,31,33].contains i
def active44 (i : ℕ) : Bool := (i < 19) || [22,24,27,30,31,32].contains i
def active45 (i : ℕ) : Bool := (i < 19) || [22,24,27,30,31,33].contains i
def active46 (i : ℕ) : Bool := (i < 19) || [23,24,27,30,31,32].contains i
def active47 (i : ℕ) : Bool := (i < 19) || [23,24,27,30,31,33].contains i
def active48 (i : ℕ) : Bool := (i < 19) || [20,21,28,30,31,32].contains i
def active49 (i : ℕ) : Bool := (i < 19) || [20,21,28,30,31,33].contains i
def active50 (i : ℕ) : Bool := (i < 19) || [20,22,28,30,31,32].contains i
def active51 (i : ℕ) : Bool := (i < 19) || [20,22,28,30,31,33].contains i
def active52 (i : ℕ) : Bool := (i < 19) || [20,23,28,30,31,32].contains i
def active53 (i : ℕ) : Bool := (i < 19) || [20,23,28,30,31,33].contains i
def active54 (i : ℕ) : Bool := (i < 19) || [21,24,28,30,31,32].contains i
def active55 (i : ℕ) : Bool := (i < 19) || [21,24,28,30,31,33].contains i
def active56 (i : ℕ) : Bool := (i < 19) || [22,24,28,30,31,32].contains i
def active57 (i : ℕ) : Bool := (i < 19) || [22,24,28,30,31,33].contains i
def active58 (i : ℕ) : Bool := (i < 19) || [23,24,28,30,31,32].contains i
def active59 (i : ℕ) : Bool := (i < 19) || [23,24,28,30,31,33].contains i
def active60 (i : ℕ) : Bool := (i < 19) || [20,21,29,30,31,32].contains i
def active61 (i : ℕ) : Bool := (i < 19) || [20,21,29,30,31,33].contains i
def active62 (i : ℕ) : Bool := (i < 19) || [20,22,29,30,31,32].contains i
def active63 (i : ℕ) : Bool := (i < 19) || [20,22,29,30,31,33].contains i
def active64 (i : ℕ) : Bool := (i < 19) || [20,23,29,30,31,32].contains i
def active65 (i : ℕ) : Bool := (i < 19) || [20,23,29,30,31,33].contains i
def active66 (i : ℕ) : Bool := (i < 19) || [21,24,29,30,31,32].contains i
def active67 (i : ℕ) : Bool := (i < 19) || [21,24,29,30,31,33].contains i
def active68 (i : ℕ) : Bool := (i < 19) || [22,24,29,30,31,32].contains i
def active69 (i : ℕ) : Bool := (i < 19) || [22,24,29,30,31,33].contains i
def active70 (i : ℕ) : Bool := (i < 19) || [23,24,29,30,31,32].contains i
def active71 (i : ℕ) : Bool := (i < 19) || [23,24,29,30,31,33].contains i
def active (branch : Fin 72) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47, active48, active49, active50, active51, active52, active53, active54, active55, active56, active57, active58, active59, active60, active61, active62, active63, active64, active65, active66, active67, active68, active69, active70, active71] branch
def Satisfies (branch : Fin 72) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,750),(12,25),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(20,50),(30,50),(32,550)]
private def b0wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(25,TerminalTransportSmallRowTable.r12.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(50,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,3425),(11,15800),(12,7400),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(20,3200),(30,450),(33,11600)]
private def b1wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(3425,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(7400,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(3200,TerminalTransportSmallRowTable.r20.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,750),(12,25),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(20,50),(30,50),(32,550)]
private def b2wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(25,TerminalTransportSmallRowTable.r12.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(50,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,3425),(11,15800),(12,7400),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(20,3200),(30,450),(33,11600)]
private def b3wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(3425,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(7400,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(3200,TerminalTransportSmallRowTable.r20.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,750),(12,25),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(20,50),(30,50),(32,550)]
private def b4wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(750,TerminalTransportSmallRowTable.r10.form),(25,TerminalTransportSmallRowTable.r12.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(50,TerminalTransportSmallRowTable.r20.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,3425),(11,15800),(12,7400),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(20,3200),(30,450),(33,11600)]
private def b5wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(3425,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(7400,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(3200,TerminalTransportSmallRowTable.r20.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,800),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(24,25),(30,50),(32,550)]
private def b6wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(800,TerminalTransportSmallRowTable.r10.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(25,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,6625),(11,15800),(12,5800),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(24,1600),(30,450),(33,11600)]
private def b7wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(6625,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(5800,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(1600,TerminalTransportSmallRowTable.r24.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,800),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(24,25),(30,50),(32,550)]
private def b8wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(800,TerminalTransportSmallRowTable.r10.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(25,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,6625),(11,15800),(12,5800),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(24,1600),(30,450),(33,11600)]
private def b9wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(6625,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(5800,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(1600,TerminalTransportSmallRowTable.r24.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(1,1900),(2,61500),(4,2400),(6,-9100),(7,4550),(8,25),(9,450),(10,800),(13,-700),(14,50),(15,750),(16,650),(17,300),(19,6),(24,25),(30,50),(32,550)]
private def b10wq : List (ℤ × Form) := [(1900,TerminalTransportSmallRowTable.r1.form),(61500,TerminalTransportSmallRowTable.r2.form),(2400,TerminalTransportSmallRowTable.r4.form),(-9100,TerminalTransportSmallRowTable.r6.form),(4550,TerminalTransportSmallRowTable.r7.form),(25,TerminalTransportSmallRowTable.r8.form),(450,TerminalTransportSmallRowTable.r9.form),(800,TerminalTransportSmallRowTable.r10.form),(-700,TerminalTransportSmallRowTable.r13.form),(50,TerminalTransportSmallRowTable.r14.form),(750,TerminalTransportSmallRowTable.r15.form),(650,TerminalTransportSmallRowTable.r16.form),(300,TerminalTransportSmallRowTable.r17.form),(6,TerminalTransportSmallRowTable.r19.form),(25,TerminalTransportSmallRowTable.r24.form),(50,TerminalTransportSmallRowTable.r30.form),(550,TerminalTransportSmallRowTable.r32.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 254603269 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(1,22100),(2,763500),(4,29600),(6,-112900),(7,56450),(9,3425),(10,6625),(11,15800),(12,5800),(13,-5400),(14,3200),(15,3425),(16,2200),(18,125),(19,74),(24,1600),(30,450),(33,11600)]
private def b11wq : List (ℤ × Form) := [(22100,TerminalTransportSmallRowTable.r1.form),(763500,TerminalTransportSmallRowTable.r2.form),(29600,TerminalTransportSmallRowTable.r4.form),(-112900,TerminalTransportSmallRowTable.r6.form),(56450,TerminalTransportSmallRowTable.r7.form),(3425,TerminalTransportSmallRowTable.r9.form),(6625,TerminalTransportSmallRowTable.r10.form),(15800,TerminalTransportSmallRowTable.r11.form),(5800,TerminalTransportSmallRowTable.r12.form),(-5400,TerminalTransportSmallRowTable.r13.form),(3200,TerminalTransportSmallRowTable.r14.form),(3425,TerminalTransportSmallRowTable.r15.form),(2200,TerminalTransportSmallRowTable.r16.form),(125,TerminalTransportSmallRowTable.r18.form),(74,TerminalTransportSmallRowTable.r19.form),(1600,TerminalTransportSmallRowTable.r24.form),(450,TerminalTransportSmallRowTable.r30.form),(11600,TerminalTransportSmallRowTable.r33.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 2995623051 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,5970),(12,199),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(20,398),(25,48),(30,398),(32,4378)]
private def b12wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(5970,TerminalTransportSmallRowTable.r10.form),(199,TerminalTransportSmallRowTable.r12.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(398,TerminalTransportSmallRowTable.r20.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,27263),(11,125768),(12,58904),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(20,25472),(25,592),(30,3582),(33,92336)]
private def b13wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(27263,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(58904,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(25472,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,5970),(12,199),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(20,398),(25,48),(30,398),(32,4378)]
private def b14wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(5970,TerminalTransportSmallRowTable.r10.form),(199,TerminalTransportSmallRowTable.r12.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(398,TerminalTransportSmallRowTable.r20.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,27263),(11,125768),(12,58904),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(20,25472),(25,592),(30,3582),(33,92336)]
private def b15wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(27263,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(58904,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(25472,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,5970),(12,199),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(20,398),(25,48),(30,398),(32,4378)]
private def b16wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(5970,TerminalTransportSmallRowTable.r10.form),(199,TerminalTransportSmallRowTable.r12.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(398,TerminalTransportSmallRowTable.r20.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,27263),(11,125768),(12,58904),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(20,25472),(25,592),(30,3582),(33,92336)]
private def b17wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(27263,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(58904,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(25472,TerminalTransportSmallRowTable.r20.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,6368),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(24,199),(25,48),(30,398),(32,4378)]
private def b18wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(6368,TerminalTransportSmallRowTable.r10.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(199,TerminalTransportSmallRowTable.r24.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,52735),(11,125768),(12,46168),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(24,12736),(25,592),(30,3582),(33,92336)]
private def b19wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(52735,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(46168,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(12736,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,6368),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(24,199),(25,48),(30,398),(32,4378)]
private def b20wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(6368,TerminalTransportSmallRowTable.r10.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(199,TerminalTransportSmallRowTable.r24.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,52735),(11,125768),(12,46168),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(24,12736),(25,592),(30,3582),(33,92336)]
private def b21wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(52735,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(46168,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(12736,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(1,15124),(2,491748),(4,19200),(5,48),(6,-72532),(7,36266),(8,199),(9,3582),(10,6368),(13,-5572),(14,398),(15,5970),(16,5174),(17,2388),(24,199),(25,48),(30,398),(32,4378)]
private def b22wq : List (ℤ × Form) := [(15124,TerminalTransportSmallRowTable.r1.form),(491748,TerminalTransportSmallRowTable.r2.form),(19200,TerminalTransportSmallRowTable.r4.form),(48,TerminalTransportSmallRowTable.r5.form),(-72532,TerminalTransportSmallRowTable.r6.form),(36266,TerminalTransportSmallRowTable.r7.form),(199,TerminalTransportSmallRowTable.r8.form),(3582,TerminalTransportSmallRowTable.r9.form),(6368,TerminalTransportSmallRowTable.r10.form),(-5572,TerminalTransportSmallRowTable.r13.form),(398,TerminalTransportSmallRowTable.r14.form),(5970,TerminalTransportSmallRowTable.r15.form),(5174,TerminalTransportSmallRowTable.r16.form),(2388,TerminalTransportSmallRowTable.r17.form),(199,TerminalTransportSmallRowTable.r24.form),(48,TerminalTransportSmallRowTable.r25.form),(398,TerminalTransportSmallRowTable.r30.form),(4378,TerminalTransportSmallRowTable.r32.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 2044576777 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(1,175916),(2,6104692),(4,236800),(5,592),(6,-899868),(7,449934),(9,27263),(10,52735),(11,125768),(12,46168),(13,-42984),(14,25472),(15,27263),(16,17512),(18,995),(24,12736),(25,592),(30,3582),(33,92336)]
private def b23wq : List (ℤ × Form) := [(175916,TerminalTransportSmallRowTable.r1.form),(6104692,TerminalTransportSmallRowTable.r2.form),(236800,TerminalTransportSmallRowTable.r4.form),(592,TerminalTransportSmallRowTable.r5.form),(-899868,TerminalTransportSmallRowTable.r6.form),(449934,TerminalTransportSmallRowTable.r7.form),(27263,TerminalTransportSmallRowTable.r9.form),(52735,TerminalTransportSmallRowTable.r10.form),(125768,TerminalTransportSmallRowTable.r11.form),(46168,TerminalTransportSmallRowTable.r12.form),(-42984,TerminalTransportSmallRowTable.r13.form),(25472,TerminalTransportSmallRowTable.r14.form),(27263,TerminalTransportSmallRowTable.r15.form),(17512,TerminalTransportSmallRowTable.r16.form),(995,TerminalTransportSmallRowTable.r18.form),(12736,TerminalTransportSmallRowTable.r24.form),(592,TerminalTransportSmallRowTable.r25.form),(3582,TerminalTransportSmallRowTable.r30.form),(92336,TerminalTransportSmallRowTable.r33.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 24066354807 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b24w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1800327910621127220),(12,60010930354037574),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(20,120021860708075148),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b24wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1800327910621127220,TerminalTransportSmallRowTable.r10.form),(60010930354037574,TerminalTransportSmallRowTable.r12.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(120021860708075148,TerminalTransportSmallRowTable.r20.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b24w_scan : scanOk active24 rows.toList 0 b24w b24wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b24w b24wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).1
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b25w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,8221497458503147638),(11,37926907983751746768),(12,17763235384795121904),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(20,7681399085316809472),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b25wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(8221497458503147638,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(17763235384795121904,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(7681399085316809472,TerminalTransportSmallRowTable.r20.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b25w_scan : scanOk active25 rows.toList 0 b25w b25wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b25w b25wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).1
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b26w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1800327910621127220),(12,60010930354037574),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(20,120021860708075148),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b26wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1800327910621127220,TerminalTransportSmallRowTable.r10.form),(60010930354037574,TerminalTransportSmallRowTable.r12.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(120021860708075148,TerminalTransportSmallRowTable.r20.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b26w_scan : scanOk active26 rows.toList 0 b26w b26wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b26w b26wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).1
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b27w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,8221497458503147638),(11,37926907983751746768),(12,17763235384795121904),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(20,7681399085316809472),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b27wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(8221497458503147638,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(17763235384795121904,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(7681399085316809472,TerminalTransportSmallRowTable.r20.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b27w_scan : scanOk active27 rows.toList 0 b27w b27wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b27w b27wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).1
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b28w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1800327910621127220),(12,60010930354037574),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(20,120021860708075148),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b28wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1800327910621127220,TerminalTransportSmallRowTable.r10.form),(60010930354037574,TerminalTransportSmallRowTable.r12.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(120021860708075148,TerminalTransportSmallRowTable.r20.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b28w_scan : scanOk active28 rows.toList 0 b28w b28wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b28w b28wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).1
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b29w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,8221497458503147638),(11,37926907983751746768),(12,17763235384795121904),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(20,7681399085316809472),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b29wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(8221497458503147638,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(17763235384795121904,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(7681399085316809472,TerminalTransportSmallRowTable.r20.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b29w_scan : scanOk active29 rows.toList 0 b29w b29wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b29w b29wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).1
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b30w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1920349771329202368),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(24,60010930354037574),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b30wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1920349771329202368,TerminalTransportSmallRowTable.r10.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(60010930354037574,TerminalTransportSmallRowTable.r24.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b30w_scan : scanOk active30 rows.toList 0 b30w b30wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b30w b30wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).1
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b31w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,15902896543819957110),(11,37926907983751746768),(12,13922535842136717168),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(24,3840699542658404736),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b31wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(15902896543819957110,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(13922535842136717168,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(3840699542658404736,TerminalTransportSmallRowTable.r24.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b31w_scan : scanOk active31 rows.toList 0 b31w b31wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b31w b31wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).1
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b32w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1920349771329202368),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(24,60010930354037574),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b32wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1920349771329202368,TerminalTransportSmallRowTable.r10.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(60010930354037574,TerminalTransportSmallRowTable.r24.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b32w_scan : scanOk active32 rows.toList 0 b32w b32wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b32w b32wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).1
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b33w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,15902896543819957110),(11,37926907983751746768),(12,13922535842136717168),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(24,3840699542658404736),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b33wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(15902896543819957110,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(13922535842136717168,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(3840699542658404736,TerminalTransportSmallRowTable.r24.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b33w_scan : scanOk active33 rows.toList 0 b33w b33wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b33w b33wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).1
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b34w : Weights := [(0,13786750800162152004),(1,3412095709132230828),(2,4720027977713957412),(3,18645206889400),(5,-10921989324434838468),(8,60010930354037574),(9,1080196746372676332),(10,1920349771329202368),(13,-1680306049913052072),(14,120021860708075148),(15,1800327910621127220),(16,1560284189204976924),(17,720131164248450888),(24,60010930354037574),(26,91),(30,120021860708075148),(32,1320240467788826628)]
private def b34wq : List (ℤ × Form) := [(13786750800162152004,TerminalTransportSmallRowTable.r0.form),(3412095709132230828,TerminalTransportSmallRowTable.r1.form),(4720027977713957412,TerminalTransportSmallRowTable.r2.form),(18645206889400,TerminalTransportSmallRowTable.r3.form),(-10921989324434838468,TerminalTransportSmallRowTable.r5.form),(60010930354037574,TerminalTransportSmallRowTable.r8.form),(1080196746372676332,TerminalTransportSmallRowTable.r9.form),(1920349771329202368,TerminalTransportSmallRowTable.r10.form),(-1680306049913052072,TerminalTransportSmallRowTable.r13.form),(120021860708075148,TerminalTransportSmallRowTable.r14.form),(1800327910621127220,TerminalTransportSmallRowTable.r15.form),(1560284189204976924,TerminalTransportSmallRowTable.r16.form),(720131164248450888,TerminalTransportSmallRowTable.r17.form),(60010930354037574,TerminalTransportSmallRowTable.r24.form),(91,TerminalTransportSmallRowTable.r26.form),(120021860708075148,TerminalTransportSmallRowTable.r30.form),(1320240467788826628,TerminalTransportSmallRowTable.r32.form)]
private theorem b34w_scan : scanOk active34 rows.toList 0 b34w b34wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b34w b34wq 36607139872259370082810 x hx h (by decide)
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).1
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b35w : Weights := [(0,170624556680840500716),(1,38375719488857836932),(2,69453759959206138908),(3,231323500858600),(5,-135504680739416842092),(9,8221497458503147638),(10,15902896543819957110),(11,37926907983751746768),(12,13922535842136717168),(13,-12962360956472115984),(14,7681399085316809472),(15,8221497458503147638),(16,5280961871155306512),(18,300054651770187870),(24,3840699542658404736),(26,1129),(30,1080196746372676332),(33,27845071684273434336)]
private def b35wq : List (ℤ × Form) := [(170624556680840500716,TerminalTransportSmallRowTable.r0.form),(38375719488857836932,TerminalTransportSmallRowTable.r1.form),(69453759959206138908,TerminalTransportSmallRowTable.r2.form),(231323500858600,TerminalTransportSmallRowTable.r3.form),(-135504680739416842092,TerminalTransportSmallRowTable.r5.form),(8221497458503147638,TerminalTransportSmallRowTable.r9.form),(15902896543819957110,TerminalTransportSmallRowTable.r10.form),(37926907983751746768,TerminalTransportSmallRowTable.r11.form),(13922535842136717168,TerminalTransportSmallRowTable.r12.form),(-12962360956472115984,TerminalTransportSmallRowTable.r13.form),(7681399085316809472,TerminalTransportSmallRowTable.r14.form),(8221497458503147638,TerminalTransportSmallRowTable.r15.form),(5280961871155306512,TerminalTransportSmallRowTable.r16.form),(300054651770187870,TerminalTransportSmallRowTable.r18.form),(3840699542658404736,TerminalTransportSmallRowTable.r24.form),(1129,TerminalTransportSmallRowTable.r26.form),(1080196746372676332,TerminalTransportSmallRowTable.r30.form),(27845071684273434336,TerminalTransportSmallRowTable.r33.form)]
private theorem b35w_scan : scanOk active35 rows.toList 0 b35w b35wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b35w b35wq 232890446579384631213574 x hx h (by decide)
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).1
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b36w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3600655573994276010),(12,120021852466475867),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(20,240043704932951734),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b36wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3600655573994276010,TerminalTransportSmallRowTable.r10.form),(120021852466475867,TerminalTransportSmallRowTable.r12.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(240043704932951734,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b36w_scan : scanOk active36 rows.toList 0 b36w b36wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b36w b36wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).1
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b37w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,16442993787907193779),(11,75853810758812747944),(12,35526468330076856632),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(20,15362797115708910976),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b37wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(16442993787907193779,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(35526468330076856632,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(15362797115708910976,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b37w_scan : scanOk active37 rows.toList 0 b37w b37wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b37w b37wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).1
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b38w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3600655573994276010),(12,120021852466475867),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(20,240043704932951734),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b38wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3600655573994276010,TerminalTransportSmallRowTable.r10.form),(120021852466475867,TerminalTransportSmallRowTable.r12.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(240043704932951734,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b38w_scan : scanOk active38 rows.toList 0 b38w b38wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b38w b38wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).1
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b39w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,16442993787907193779),(11,75853810758812747944),(12,35526468330076856632),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(20,15362797115708910976),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b39wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(16442993787907193779,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(35526468330076856632,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(15362797115708910976,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b39w_scan : scanOk active39 rows.toList 0 b39w b39wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b39w b39wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).1
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b40w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3600655573994276010),(12,120021852466475867),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(20,240043704932951734),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b40wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3600655573994276010,TerminalTransportSmallRowTable.r10.form),(120021852466475867,TerminalTransportSmallRowTable.r12.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(240043704932951734,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b40w_scan : scanOk active40 rows.toList 0 b40w b40wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b40w b40wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).1
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b41w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,16442993787907193779),(11,75853810758812747944),(12,35526468330076856632),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(20,15362797115708910976),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b41wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(16442993787907193779,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(35526468330076856632,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(15362797115708910976,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b41w_scan : scanOk active41 rows.toList 0 b41w b41wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b41w b41wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).1
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b42w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3840699278927227744),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(24,120021852466475867),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b42wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3840699278927227744,TerminalTransportSmallRowTable.r10.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(120021852466475867,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b42w_scan : scanOk active42 rows.toList 0 b42w b42wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b42w b42wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).1
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b43w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,31805790903616104755),(11,75853810758812747944),(12,27845069772222401144),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(24,7681398557854455488),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b43wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(31805790903616104755,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(27845069772222401144,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(7681398557854455488,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b43w_scan : scanOk active43 rows.toList 0 b43w b43wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b43w b43wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).1
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b44w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3840699278927227744),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(24,120021852466475867),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b44wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3840699278927227744,TerminalTransportSmallRowTable.r10.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(120021852466475867,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b44w_scan : scanOk active44 rows.toList 0 b44w b44wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b44w b44wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).1
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b45w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,31805790903616104755),(11,75853810758812747944),(12,27845069772222401144),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(24,7681398557854455488),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b45wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(31805790903616104755,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(27845069772222401144,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(7681398557854455488,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b45w_scan : scanOk active45 rows.toList 0 b45w b45wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b45w b45wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).1
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b46w : Weights := [(0,27573542945520733424),(1,6824234188256672116),(2,9442499022705411796),(3,80528996329600),(5,-21843977148898607794),(8,120021852466475867),(9,2160393344396565606),(10,3840699278927227744),(13,-3360611869061324276),(14,240043704932951734),(15,3600655573994276010),(16,3120568164128372542),(17,1440262229597710404),(24,120021852466475867),(27,182),(30,240043704932951734),(32,2640480754262469074)]
private def b46wq : List (ℤ × Form) := [(27573542945520733424,TerminalTransportSmallRowTable.r0.form),(6824234188256672116,TerminalTransportSmallRowTable.r1.form),(9442499022705411796,TerminalTransportSmallRowTable.r2.form),(80528996329600,TerminalTransportSmallRowTable.r3.form),(-21843977148898607794,TerminalTransportSmallRowTable.r5.form),(120021852466475867,TerminalTransportSmallRowTable.r8.form),(2160393344396565606,TerminalTransportSmallRowTable.r9.form),(3840699278927227744,TerminalTransportSmallRowTable.r10.form),(-3360611869061324276,TerminalTransportSmallRowTable.r13.form),(240043704932951734,TerminalTransportSmallRowTable.r14.form),(3600655573994276010,TerminalTransportSmallRowTable.r15.form),(3120568164128372542,TerminalTransportSmallRowTable.r16.form),(1440262229597710404,TerminalTransportSmallRowTable.r17.form),(120021852466475867,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r27.form),(240043704932951734,TerminalTransportSmallRowTable.r30.form),(2640480754262469074,TerminalTransportSmallRowTable.r32.form)]
private theorem b46w_scan : scanOk active46 rows.toList 0 b46w b46wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b46w b46wq 73742741945226525719771 x hx h (by decide)
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).1
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b47w : Weights := [(0,341249626372685312976),(1,76751970151021182604),(2,138937828564621881764),(3,999090514902400),(5,-271009342869302507686),(9,16442993787907193779),(10,31805790903616104755),(11,75853810758812747944),(12,27845069772222401144),(13,-25924720132758787272),(14,15362797115708910976),(15,16442993787907193779),(16,10561923017049876296),(18,600109262332379335),(24,7681398557854455488),(27,2258),(30,2160393344396565606),(33,55690139544444802288)]
private def b47wq : List (ℤ × Form) := [(341249626372685312976,TerminalTransportSmallRowTable.r0.form),(76751970151021182604,TerminalTransportSmallRowTable.r1.form),(138937828564621881764,TerminalTransportSmallRowTable.r2.form),(999090514902400,TerminalTransportSmallRowTable.r3.form),(-271009342869302507686,TerminalTransportSmallRowTable.r5.form),(16442993787907193779,TerminalTransportSmallRowTable.r9.form),(31805790903616104755,TerminalTransportSmallRowTable.r10.form),(75853810758812747944,TerminalTransportSmallRowTable.r11.form),(27845069772222401144,TerminalTransportSmallRowTable.r12.form),(-25924720132758787272,TerminalTransportSmallRowTable.r13.form),(15362797115708910976,TerminalTransportSmallRowTable.r14.form),(16442993787907193779,TerminalTransportSmallRowTable.r15.form),(10561923017049876296,TerminalTransportSmallRowTable.r16.form),(600109262332379335,TerminalTransportSmallRowTable.r18.form),(7681398557854455488,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r27.form),(2160393344396565606,TerminalTransportSmallRowTable.r30.form),(55690139544444802288,TerminalTransportSmallRowTable.r33.form)]
private theorem b47w_scan : scanOk active47 rows.toList 0 b47w b47wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b47w b47wq 472337339203111293893421 x hx h (by decide)
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).1
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b48w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7201311640084043070),(12,240043721336134769),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(20,480087442672269538),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b48wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7201311640084043070,TerminalTransportSmallRowTable.r10.form),(240043721336134769,TerminalTransportSmallRowTable.r12.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(480087442672269538,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b48w_scan : scanOk active48 rows.toList 0 b48w b48wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b48w b48wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).1
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b49w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,32885989823050463353),(11,151707631884437174008),(12,71052941515495891624),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(20,30725596331025250432),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b49wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(32885989823050463353,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(71052941515495891624,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(30725596331025250432,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b49w_scan : scanOk active49 rows.toList 0 b49w b49wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b49w b49wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).1
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b50w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7201311640084043070),(12,240043721336134769),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(20,480087442672269538),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b50wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7201311640084043070,TerminalTransportSmallRowTable.r10.form),(240043721336134769,TerminalTransportSmallRowTable.r12.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(480087442672269538,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b50w_scan : scanOk active50 rows.toList 0 b50w b50wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b50w b50wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).1
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b51w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,32885989823050463353),(11,151707631884437174008),(12,71052941515495891624),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(20,30725596331025250432),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b51wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(32885989823050463353,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(71052941515495891624,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(30725596331025250432,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b51w_scan : scanOk active51 rows.toList 0 b51w b51wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b51w b51wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).1
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b52w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7201311640084043070),(12,240043721336134769),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(20,480087442672269538),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b52wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7201311640084043070,TerminalTransportSmallRowTable.r10.form),(240043721336134769,TerminalTransportSmallRowTable.r12.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(480087442672269538,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b52w_scan : scanOk active52 rows.toList 0 b52w b52wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b52w b52wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).1
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b53w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,32885989823050463353),(11,151707631884437174008),(12,71052941515495891624),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(20,30725596331025250432),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b53wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(32885989823050463353,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(71052941515495891624,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(30725596331025250432,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b53w_scan : scanOk active53 rows.toList 0 b53w b53wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b53w b53wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).1
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b54w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7681399082756312608),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(24,240043721336134769),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b54wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7681399082756312608,TerminalTransportSmallRowTable.r10.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(240043721336134769,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b54w_scan : scanOk active54 rows.toList 0 b54w b54wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b54w b54wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).1
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b55w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,63611586154075713785),(11,151707631884437174008),(12,55690143349983266408),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(24,15362798165512625216),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b55wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(63611586154075713785,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(55690143349983266408,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(15362798165512625216,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b55w_scan : scanOk active55 rows.toList 0 b55w b55wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b55w b55wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).1
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b56w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7681399082756312608),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(24,240043721336134769),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b56wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7681399082756312608,TerminalTransportSmallRowTable.r10.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(240043721336134769,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b56w_scan : scanOk active56 rows.toList 0 b56w b56wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b56w b56wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).1
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b57w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,63611586154075713785),(11,151707631884437174008),(12,55690143349983266408),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(24,15362798165512625216),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b57wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(63611586154075713785,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(55690143349983266408,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(15362798165512625216,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b57w_scan : scanOk active57 rows.toList 0 b57w b57wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b57w b57wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).1
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b58w : Weights := [(0,55147003182266218488),(1,13648382831979502532),(2,18880111904562283172),(3,74580827557600),(5,-43687957283176527958),(8,240043721336134769),(9,4320786984050425842),(10,7681399082756312608),(13,-6721224197411773532),(14,480087442672269538),(15,7201311640084043070),(16,6241136754739503994),(17,2880524656033617228),(24,240043721336134769),(28,182),(30,480087442672269538),(32,5280961869394964918)]
private def b58wq : List (ℤ × Form) := [(55147003182266218488,TerminalTransportSmallRowTable.r0.form),(13648382831979502532,TerminalTransportSmallRowTable.r1.form),(18880111904562283172,TerminalTransportSmallRowTable.r2.form),(74580827557600,TerminalTransportSmallRowTable.r3.form),(-43687957283176527958,TerminalTransportSmallRowTable.r5.form),(240043721336134769,TerminalTransportSmallRowTable.r8.form),(4320786984050425842,TerminalTransportSmallRowTable.r9.form),(7681399082756312608,TerminalTransportSmallRowTable.r10.form),(-6721224197411773532,TerminalTransportSmallRowTable.r13.form),(480087442672269538,TerminalTransportSmallRowTable.r14.form),(7201311640084043070,TerminalTransportSmallRowTable.r15.form),(6241136754739503994,TerminalTransportSmallRowTable.r16.form),(2880524656033617228,TerminalTransportSmallRowTable.r17.form),(240043721336134769,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r28.form),(480087442672269538,TerminalTransportSmallRowTable.r30.form),(5280961869394964918,TerminalTransportSmallRowTable.r32.form)]
private theorem b58w_scan : scanOk active58 rows.toList 0 b58w b58wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b58w b58wq 146428559439747403861457 x hx h (by decide)
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).1
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b59w : Weights := [(0,682498226495861916712),(1,153502877904264282908),(2,277815039744217187748),(3,925294003434400),(5,-542018722776992308402),(9,32885989823050463353),(10,63611586154075713785),(11,151707631884437174008),(12,55690143349983266408),(13,-51849443808605110104),(14,30725596331025250432),(15,32885989823050463353),(16,21123847477579859672),(18,1200218606680673845),(24,15362798165512625216),(28,2258),(30,4320786984050425842),(33,111380286699966532816)]
private def b59wq : List (ℤ × Form) := [(682498226495861916712,TerminalTransportSmallRowTable.r0.form),(153502877904264282908,TerminalTransportSmallRowTable.r1.form),(277815039744217187748,TerminalTransportSmallRowTable.r2.form),(925294003434400,TerminalTransportSmallRowTable.r3.form),(-542018722776992308402,TerminalTransportSmallRowTable.r5.form),(32885989823050463353,TerminalTransportSmallRowTable.r9.form),(63611586154075713785,TerminalTransportSmallRowTable.r10.form),(151707631884437174008,TerminalTransportSmallRowTable.r11.form),(55690143349983266408,TerminalTransportSmallRowTable.r12.form),(-51849443808605110104,TerminalTransportSmallRowTable.r13.form),(30725596331025250432,TerminalTransportSmallRowTable.r14.form),(32885989823050463353,TerminalTransportSmallRowTable.r15.form),(21123847477579859672,TerminalTransportSmallRowTable.r16.form),(1200218606680673845,TerminalTransportSmallRowTable.r18.form),(15362798165512625216,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r28.form),(4320786984050425842,TerminalTransportSmallRowTable.r30.form),(111380286699966532816,TerminalTransportSmallRowTable.r33.form)]
private theorem b59w_scan : scanOk active59 rows.toList 0 b59w b59wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b59w b59wq 931561786001059373305287 x hx h (by decide)
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).1
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b60w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7201311145588086210),(12,240043704852936207),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(20,480087409705872414),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b60wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7201311145588086210,TerminalTransportSmallRowTable.r10.form),(240043704852936207,TerminalTransportSmallRowTable.r12.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(480087409705872414,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b60w_scan : scanOk active60 rows.toList 0 b60w b60wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b60w b60wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).1
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b61w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,32885987564852260359),(11,151707621467055682824),(12,71052936636469117272),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(20,30725594221175834496),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b61wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(32885987564852260359,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(71052936636469117272,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(30725594221175834496,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b61w_scan : scanOk active61 rows.toList 0 b61w b61wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b61w b61wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).1
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b62w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7201311145588086210),(12,240043704852936207),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(20,480087409705872414),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b62wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7201311145588086210,TerminalTransportSmallRowTable.r10.form),(240043704852936207,TerminalTransportSmallRowTable.r12.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(480087409705872414,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b62w_scan : scanOk active62 rows.toList 0 b62w b62wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b62w b62wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).1
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b63w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,32885987564852260359),(11,151707621467055682824),(12,71052936636469117272),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(20,30725594221175834496),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b63wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(32885987564852260359,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(71052936636469117272,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(30725594221175834496,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b63w_scan : scanOk active63 rows.toList 0 b63w b63wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b63w b63wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).1
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b64w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7201311145588086210),(12,240043704852936207),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(20,480087409705872414),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b64wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7201311145588086210,TerminalTransportSmallRowTable.r10.form),(240043704852936207,TerminalTransportSmallRowTable.r12.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(480087409705872414,TerminalTransportSmallRowTable.r20.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b64w_scan : scanOk active64 rows.toList 0 b64w b64wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b64w b64wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).1
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b65w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,32885987564852260359),(11,151707621467055682824),(12,71052936636469117272),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(20,30725594221175834496),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b65wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(32885987564852260359,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(71052936636469117272,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(30725594221175834496,TerminalTransportSmallRowTable.r20.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b65w_scan : scanOk active65 rows.toList 0 b65w b65wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b65w b65wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).1
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b66w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7681398555293958624),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(24,240043704852936207),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b66wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7681398555293958624,TerminalTransportSmallRowTable.r10.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(240043704852936207,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b66w_scan : scanOk active66 rows.toList 0 b66w b66wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b66w b66wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).1
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b67w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,63611581786028094855),(11,151707621467055682824),(12,55690139525881200024),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(24,15362797110587917248),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b67wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(63611581786028094855,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(55690139525881200024,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(15362797110587917248,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b67w_scan : scanOk active67 rows.toList 0 b67w b67wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b67w b67wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).1
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b68w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7681398555293958624),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(24,240043704852936207),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b68wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7681398555293958624,TerminalTransportSmallRowTable.r10.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(240043704852936207,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b68w_scan : scanOk active68 rows.toList 0 b68w b68wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b68w b68wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).1
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b69w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,63611581786028094855),(11,151707621467055682824),(12,55690139525881200024),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(24,15362797110587917248),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b69wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(63611581786028094855,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(55690139525881200024,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(15362797110587917248,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b69w_scan : scanOk active69 rows.toList 0 b69w b69wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b69w b69wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).1
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b70w : Weights := [(0,55147085872659077320),(1,13648468371963923452),(2,18884998039117277116),(3,161057992659200),(5,-43687954283234389674),(8,240043704852936207),(9,4320786687352851726),(10,7681398555293958624),(13,-6721223735882213796),(14,480087409705872414),(15,7201311145588086210),(16,6241136326176341382),(17,2880524458235234484),(24,240043704852936207),(29,182),(30,480087409705872414),(32,5280961506764596554)]
private def b70wq : List (ℤ × Form) := [(55147085872659077320,TerminalTransportSmallRowTable.r0.form),(13648468371963923452,TerminalTransportSmallRowTable.r1.form),(18884998039117277116,TerminalTransportSmallRowTable.r2.form),(161057992659200,TerminalTransportSmallRowTable.r3.form),(-43687954283234389674,TerminalTransportSmallRowTable.r5.form),(240043704852936207,TerminalTransportSmallRowTable.r8.form),(4320786687352851726,TerminalTransportSmallRowTable.r9.form),(7681398555293958624,TerminalTransportSmallRowTable.r10.form),(-6721223735882213796,TerminalTransportSmallRowTable.r13.form),(480087409705872414,TerminalTransportSmallRowTable.r14.form),(7201311145588086210,TerminalTransportSmallRowTable.r15.form),(6241136326176341382,TerminalTransportSmallRowTable.r16.form),(2880524458235234484,TerminalTransportSmallRowTable.r17.form),(240043704852936207,TerminalTransportSmallRowTable.r24.form),(182,TerminalTransportSmallRowTable.r29.form),(480087409705872414,TerminalTransportSmallRowTable.r30.form),(5280961506764596554,TerminalTransportSmallRowTable.r32.form)]
private theorem b70w_scan : scanOk active70 rows.toList 0 b70w b70wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b70w b70wq 147485483841162974969759 x hx h (by decide)
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).1
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b71w : Weights := [(0,682499252517870539800),(1,153503940250875300388),(2,277875657036636395644),(3,1998181029804800),(5,-542018685557929955406),(9,32885987564852260359),(10,63611581786028094855),(11,151707621467055682824),(12,55690139525881200024),(13,-51849440248234220712),(14,30725594221175834496),(15,32885987564852260359),(16,21123846027058386216),(18,1200218524264681035),(24,15362797110587917248),(29,2258),(30,4320786687352851726),(33,111380279051762400048)]
private def b71wq : List (ℤ × Form) := [(682499252517870539800,TerminalTransportSmallRowTable.r0.form),(153503940250875300388,TerminalTransportSmallRowTable.r1.form),(277875657036636395644,TerminalTransportSmallRowTable.r2.form),(1998181029804800,TerminalTransportSmallRowTable.r3.form),(-542018685557929955406,TerminalTransportSmallRowTable.r5.form),(32885987564852260359,TerminalTransportSmallRowTable.r9.form),(63611581786028094855,TerminalTransportSmallRowTable.r10.form),(151707621467055682824,TerminalTransportSmallRowTable.r11.form),(55690139525881200024,TerminalTransportSmallRowTable.r12.form),(-51849440248234220712,TerminalTransportSmallRowTable.r13.form),(30725594221175834496,TerminalTransportSmallRowTable.r14.form),(32885987564852260359,TerminalTransportSmallRowTable.r15.form),(21123846027058386216,TerminalTransportSmallRowTable.r16.form),(1200218524264681035,TerminalTransportSmallRowTable.r18.form),(15362797110587917248,TerminalTransportSmallRowTable.r24.form),(2258,TerminalTransportSmallRowTable.r29.form),(4320786687352851726,TerminalTransportSmallRowTable.r30.form),(111380279051762400048,TerminalTransportSmallRowTable.r33.form)]
private theorem b71w_scan : scanOk active71 rows.toList 0 b71w b71wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b71w b71wq 944674678089743436237833 x hx h (by decide)
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).1
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).2
    (by decide +kernel)
end case71
end terminalTransportSmall
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelTerminalTransportSmall

-- merged module BetaKernelTerminalTransportSmallRows
section Merged_BetaKernelTerminalTransportSmallRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportSmall
open TerminalTransportSmallRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.terminalTransportSmall.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.terminalTransportSmall.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.terminalTransportSmall.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.terminalTransportSmall.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.terminalTransportSmall.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.terminalTransportSmall.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.terminalTransportSmall.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.terminalTransportSmall.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.terminalTransportSmall.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.terminalTransportSmall.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.terminalTransportSmall.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.terminalTransportSmall.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.terminalTransportSmall.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.terminalTransportSmall.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.terminalTransportSmall.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.terminalTransportSmall.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.terminalTransportSmall.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.terminalTransportSmall.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := (((24 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((20 : ℚ) * ((x 17) + (x 19))) + ((3 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((16 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + ((184 : ℚ) * (x 4)) + ((144 : ℚ) * (x 5)) + ((0 : ℚ) * (x 7)) + ((-208 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.terminalTransportSmall.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.terminalTransportSmall.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.terminalTransportSmall.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.terminalTransportSmall.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.terminalTransportSmall.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.terminalTransportSmall.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.terminalTransportSmall.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.terminalTransportSmall.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.terminalTransportSmall.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.terminalTransportSmall.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.terminalTransportSmall.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.terminalTransportSmall.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((25165824 : ℚ) + ((-(134 : ℚ)) * (x 4)) + ((-(96 : ℚ)) * (x 5)) + ((126 : ℚ) * (x 6)) + ((-(24 : ℚ)) * (x 10)) + ((-(24 : ℚ)) * (x 11)) + ((24 : ℚ) * (x 13)) + ((-(9 : ℚ)) * (x 15)) + ((-(19 : ℚ)) * (x 17)) + ((-(1 : ℚ)) * (x 19))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.terminalTransportSmall.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := ((x 16) ≥ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.terminalTransportSmall.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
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
  row30 : Predicate30 x
  row31 : Predicate31 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x ∨ Predicate23 x
def Predicate32 (x : ℕ → ℚ) : Prop := (((4 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((1 : ℚ) * (x 11)) + ((-(1 : ℚ)) * (x 13))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.terminalTransportSmall.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]
def Predicate33 (x : ℕ → ℚ) : Prop := (((2 : ℚ) + ((1 : ℚ) * (x 11)) + ((-(2 : ℚ)) * (x 12)) + ((-(2 : ℚ)) * (x 13))) ≤ (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.terminalTransportSmall.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
  linarith only [h]
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate32 x ∨ Predicate33 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case0.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active0,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case1.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active1,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case2.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active2,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case3.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active3,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case4.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active4,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case5.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active5,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case6.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active6,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case7.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active7,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case8.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active8,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case9.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active9,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case10.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active10,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate19 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case11.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active11,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate19 x hx p
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case12.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active12,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case13.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active13,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case14.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active14,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case15.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active15,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case16.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active16,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case17.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active17,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case18.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active18,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case19.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active19,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case20.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active20,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case21.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active21,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case22.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active22,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate25 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case23.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active23,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate25 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case24.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active24,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case25.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active25,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case26.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active26,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case27.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active27,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case28.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active28,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case29.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active29,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case30.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active30,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case31.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active31,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case32.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active32,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case33.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active33,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case34.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active34,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate26 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case35.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active35,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate26 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case36.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active36,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case37.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active37,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case38.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active38,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case39.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active39,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case40.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active40,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case41.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active41,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case42.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active42,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case43.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active43,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case44.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active44,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case45.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active45,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case46.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active46,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate27 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case47.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active47,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate27 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case48.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active48,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case49.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active49,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case50.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active50,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case51.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active51,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case52.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active52,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case53.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active53,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case54.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active54,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case55.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active55,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case56.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active56,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case57.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active57,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case58.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active58,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate28 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case59.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active59,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate28 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case60.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active60,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case61.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active61,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case62.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active62,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case63.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active63,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate22 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case64.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active64,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case65.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active65,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate20 x hx h
  · exact predicate23 x hx u
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case66.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active66,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate21 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case67.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active67,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate21 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case68.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active68,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate22 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case69.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active69,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate22 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate32 x) : False := by
  apply BetaKernel.terminalTransportSmall.case70.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active70,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate32 x hx c
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i)
    (e30 : BetaKernel.terminalTransportSmall.Holds x 30) (e31 : BetaKernel.terminalTransportSmall.Holds x 31)
    (p : Predicate29 x) (h : Predicate24 x) (u : Predicate23 x) (c : Predicate33 x) : False := by
  apply BetaKernel.terminalTransportSmall.case71.infeasible x hx
  intro i active
  simp [BetaKernel.terminalTransportSmall.active71,List.contains_cons] at active
  rcases active with b | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows i b
  · exact predicate23 x hx u
  · exact predicate24 x hx h
  · exact predicate29 x hx p
  · exact e30
  · exact e31
  · exact predicate33 x hx c
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : FirstPlaneUpper x) (rows2 : FourthUpper x) (rows3 : CompanionUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.terminalTransportSmall.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.terminalTransportSmall.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u <;> rcases rows3 with c|c
  · exact exclude_case0 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case1 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case2 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case3 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case4 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case5 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case6 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case7 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case8 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case9 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case10 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case11 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case12 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case13 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case14 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case15 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case16 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case17 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case18 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case19 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case20 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case21 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case22 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case23 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case24 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case25 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case26 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case27 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case28 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case29 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case30 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case31 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case32 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case33 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case34 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case35 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case36 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case37 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case38 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case39 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case40 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case41 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case42 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case43 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case44 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case45 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case46 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case47 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case48 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case49 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case50 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case51 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case52 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case53 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case54 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case55 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case56 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case57 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case58 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case59 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case60 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case61 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case62 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case63 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case64 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case65 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case66 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case67 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case68 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case69 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case70 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
  · exact exclude_case71 x hx rows (predicate30 x hx source.row30) (predicate31 x hx source.row31) p h u c
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalTransportSmall

end Merged_BetaKernelTerminalTransportSmallRows
