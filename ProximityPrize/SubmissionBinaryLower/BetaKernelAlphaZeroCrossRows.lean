import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false

-- merged module BetaKernelAlphaZeroCross
section Merged_BetaKernelAlphaZeroCross
set_option Elab.async false
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace AlphaZeroCrossRowTable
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
def r8 : Row := ⟨(n 0 (n (-1) z z) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r9 : Row := ⟨(n 2 (n (-1) z (n 0 (n 1 z z) z)) z), .le⟩
def r10 : Row := ⟨(n 0 z (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r11 : Row := ⟨(n 5 (n (-2) z z) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))), .le⟩
def r12 : Row := ⟨(n 3 (n (-2) z (n 0 z (n 2 z z))) (n 0 (n 0 z (n 1 z z)) z)), .le⟩
def r13 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)), .eq⟩
def r14 : Row := ⟨(n 524288 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r15 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 4 z z) z) z)) (n 0 z (n 0 (n 0 (n 2 z z) z) z))), .le⟩
def r16 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n (-1) z z) z) z))), .eq⟩
def r17 : Row := ⟨(n 1048576 (n 0 (n 0 (n 0 (n 2 z z) z) (n (-1) z z)) z) (n 0 (n 0 (n 0 (n 2 z z) z) z) (n 0 z (n 0 (n (-2) z z) z)))), .le⟩
def r18 : Row := ⟨(n 3145728 (n 0 (n (-60) z (n (-3) z z)) (n 0 z (n 3 z z))) (n 0 (n 0 (n (-4) z z) z) (n 72 (n (-18) (n (-6) z z) z) (n 0 (n 18 z z) z)))), .le⟩
def r19 : Row := ⟨(n 179266549 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n 0 (n (-400) z z) (n 8000 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r23 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) (n 0 (n 2 z z) z)) (n 0 z (n 2 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 (n 4 z z) z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r26 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r27 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r28 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r29 : Row := ⟨(n 184509424 (n 0 (n 0 (n (-400) z z) z) (n (-400) z z)) (n (-1) (n (-400) z z) (n 8000 z z))), .lt⟩
def r30 : Row := ⟨(n (-662049278740993773156692) (n 0 (n 0 (n 204892383400 z z) z) (n 164112025682499396 z z)) (n 120021860708075148 (n 328238243242244196 z z) (n (-114315675511027596) z z))), .le⟩
def r31 : Row := ⟨(n (-662046329613646343741580) (n 0 (n 0 (n 442467012800 z z) z) (n 164112251988022190 z z)) (n 120021852466475867 (n 328238458277671790 z z) (n (-114302240653002784) z z))), .le⟩
def r32 : Row := ⟨(n (-1324098557040618739821780) (n 0 (n 0 (n 409784766800 z z) z) (n 328224051255589990 z z)) (n 240043721336134769 (n 656476486265661190 z z) (n (-228631350945844388) z z))), .le⟩
def r33 : Row := ⟨(n (-1324092658785923880991556) (n 0 (n 0 (n 884934025600 z z) z) (n 328224503866635578 z z)) (n 240043704852936207 (n 656476916336516378 z z) (n (-228604481229794764) z z))), .le⟩
end AlphaZeroCrossRowTable
namespace alphaZeroCross
open AlphaZeroCrossRowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0 (i : ℕ) : Bool := (i < 19) || [19,20,21,22,23].contains i
def active1 (i : ℕ) : Bool := (i < 19) || [19,20,21,22,24].contains i
def active2 (i : ℕ) : Bool := (i < 19) || [19,20,21,23,25].contains i
def active3 (i : ℕ) : Bool := (i < 19) || [19,20,21,24,25].contains i
def active4 (i : ℕ) : Bool := (i < 19) || [19,20,22,23,26].contains i
def active5 (i : ℕ) : Bool := (i < 19) || [19,20,22,24,26].contains i
def active6 (i : ℕ) : Bool := (i < 19) || [19,20,23,25,26].contains i
def active7 (i : ℕ) : Bool := (i < 19) || [19,20,24,25,26].contains i
def active8 (i : ℕ) : Bool := (i < 19) || [19,20,22,23,27].contains i
def active9 (i : ℕ) : Bool := (i < 19) || [19,20,22,24,27].contains i
def active10 (i : ℕ) : Bool := (i < 19) || [19,20,23,25,27].contains i
def active11 (i : ℕ) : Bool := (i < 19) || [19,20,24,25,27].contains i
def active12 (i : ℕ) : Bool := (i < 19) || [19,21,22,23,28].contains i
def active13 (i : ℕ) : Bool := (i < 19) || [19,21,22,24,28].contains i
def active14 (i : ℕ) : Bool := (i < 19) || [19,21,23,25,28].contains i
def active15 (i : ℕ) : Bool := (i < 19) || [19,21,24,25,28].contains i
def active16 (i : ℕ) : Bool := (i < 19) || [19,22,23,26,28].contains i
def active17 (i : ℕ) : Bool := (i < 19) || [19,22,24,26,28].contains i
def active18 (i : ℕ) : Bool := (i < 19) || [19,23,25,26,28].contains i
def active19 (i : ℕ) : Bool := (i < 19) || [19,24,25,26,28].contains i
def active20 (i : ℕ) : Bool := (i < 19) || [19,22,23,27,28].contains i
def active21 (i : ℕ) : Bool := (i < 19) || [19,22,24,27,28].contains i
def active22 (i : ℕ) : Bool := (i < 19) || [19,23,25,27,28].contains i
def active23 (i : ℕ) : Bool := (i < 19) || [19,24,25,27,28].contains i
def active24 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,29].contains i
def active25 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,29].contains i
def active26 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,29].contains i
def active27 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,29].contains i
def active28 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,29].contains i
def active29 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,29].contains i
def active30 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,29].contains i
def active31 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,29].contains i
def active32 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,29].contains i
def active33 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,29].contains i
def active34 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,29].contains i
def active35 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,29].contains i
def active36 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,29].contains i
def active37 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,29].contains i
def active38 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,29].contains i
def active39 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,29].contains i
def active40 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,29].contains i
def active41 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,29].contains i
def active42 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,29].contains i
def active43 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,29].contains i
def active44 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,29].contains i
def active45 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,29].contains i
def active46 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,29].contains i
def active47 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,29].contains i
def active48 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,30].contains i
def active49 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,30].contains i
def active50 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,30].contains i
def active51 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,30].contains i
def active52 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,30].contains i
def active53 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,30].contains i
def active54 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,30].contains i
def active55 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,30].contains i
def active56 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,30].contains i
def active57 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,30].contains i
def active58 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,30].contains i
def active59 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,30].contains i
def active60 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,30].contains i
def active61 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,30].contains i
def active62 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,30].contains i
def active63 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,30].contains i
def active64 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,30].contains i
def active65 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,30].contains i
def active66 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,30].contains i
def active67 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,30].contains i
def active68 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,30].contains i
def active69 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,30].contains i
def active70 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,30].contains i
def active71 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,30].contains i
def active72 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,31].contains i
def active73 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,31].contains i
def active74 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,31].contains i
def active75 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,31].contains i
def active76 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,31].contains i
def active77 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,31].contains i
def active78 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,31].contains i
def active79 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,31].contains i
def active80 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,31].contains i
def active81 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,31].contains i
def active82 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,31].contains i
def active83 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,31].contains i
def active84 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,31].contains i
def active85 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,31].contains i
def active86 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,31].contains i
def active87 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,31].contains i
def active88 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,31].contains i
def active89 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,31].contains i
def active90 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,31].contains i
def active91 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,31].contains i
def active92 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,31].contains i
def active93 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,31].contains i
def active94 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,31].contains i
def active95 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,31].contains i
def active96 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,32].contains i
def active97 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,32].contains i
def active98 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,32].contains i
def active99 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,32].contains i
def active100 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,32].contains i
def active101 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,32].contains i
def active102 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,32].contains i
def active103 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,32].contains i
def active104 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,32].contains i
def active105 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,32].contains i
def active106 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,32].contains i
def active107 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,32].contains i
def active108 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,32].contains i
def active109 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,32].contains i
def active110 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,32].contains i
def active111 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,32].contains i
def active112 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,32].contains i
def active113 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,32].contains i
def active114 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,32].contains i
def active115 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,32].contains i
def active116 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,32].contains i
def active117 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,32].contains i
def active118 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,32].contains i
def active119 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,32].contains i
def active120 (i : ℕ) : Bool := (i < 19) || [20,21,22,23,33].contains i
def active121 (i : ℕ) : Bool := (i < 19) || [20,21,22,24,33].contains i
def active122 (i : ℕ) : Bool := (i < 19) || [20,21,23,25,33].contains i
def active123 (i : ℕ) : Bool := (i < 19) || [20,21,24,25,33].contains i
def active124 (i : ℕ) : Bool := (i < 19) || [20,22,23,26,33].contains i
def active125 (i : ℕ) : Bool := (i < 19) || [20,22,24,26,33].contains i
def active126 (i : ℕ) : Bool := (i < 19) || [20,23,25,26,33].contains i
def active127 (i : ℕ) : Bool := (i < 19) || [20,24,25,26,33].contains i
def active128 (i : ℕ) : Bool := (i < 19) || [20,22,23,27,33].contains i
def active129 (i : ℕ) : Bool := (i < 19) || [20,22,24,27,33].contains i
def active130 (i : ℕ) : Bool := (i < 19) || [20,23,25,27,33].contains i
def active131 (i : ℕ) : Bool := (i < 19) || [20,24,25,27,33].contains i
def active132 (i : ℕ) : Bool := (i < 19) || [21,22,23,28,33].contains i
def active133 (i : ℕ) : Bool := (i < 19) || [21,22,24,28,33].contains i
def active134 (i : ℕ) : Bool := (i < 19) || [21,23,25,28,33].contains i
def active135 (i : ℕ) : Bool := (i < 19) || [21,24,25,28,33].contains i
def active136 (i : ℕ) : Bool := (i < 19) || [22,23,26,28,33].contains i
def active137 (i : ℕ) : Bool := (i < 19) || [22,24,26,28,33].contains i
def active138 (i : ℕ) : Bool := (i < 19) || [23,25,26,28,33].contains i
def active139 (i : ℕ) : Bool := (i < 19) || [24,25,26,28,33].contains i
def active140 (i : ℕ) : Bool := (i < 19) || [22,23,27,28,33].contains i
def active141 (i : ℕ) : Bool := (i < 19) || [22,24,27,28,33].contains i
def active142 (i : ℕ) : Bool := (i < 19) || [23,25,27,28,33].contains i
def active143 (i : ℕ) : Bool := (i < 19) || [24,25,27,28,33].contains i
def active (branch : Fin 144) : ℕ → Bool := ![active0, active1, active2, active3, active4, active5, active6, active7, active8, active9, active10, active11, active12, active13, active14, active15, active16, active17, active18, active19, active20, active21, active22, active23, active24, active25, active26, active27, active28, active29, active30, active31, active32, active33, active34, active35, active36, active37, active38, active39, active40, active41, active42, active43, active44, active45, active46, active47, active48, active49, active50, active51, active52, active53, active54, active55, active56, active57, active58, active59, active60, active61, active62, active63, active64, active65, active66, active67, active68, active69, active70, active71, active72, active73, active74, active75, active76, active77, active78, active79, active80, active81, active82, active83, active84, active85, active86, active87, active88, active89, active90, active91, active92, active93, active94, active95, active96, active97, active98, active99, active100, active101, active102, active103, active104, active105, active106, active107, active108, active109, active110, active111, active112, active113, active114, active115, active116, active117, active118, active119, active120, active121, active122, active123, active124, active125, active126, active127, active128, active129, active130, active131, active132, active133, active134, active135, active136, active137, active138, active139, active140, active141, active142, active143] branch
def Satisfies (branch : Fin 144) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 19
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private def b0w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,450),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(21,75)]
private def b0wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(450,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b1w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,450),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(21,75)]
private def b1wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(450,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r21.form)]
private theorem b1w_scan : scanOk active1 rows.toList 0 b1w b1wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b1w b1wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).1
    (scan_valid_pairs rows active1 b1w b1wq b1w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b2w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,450),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(21,75)]
private def b2wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(450,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r21.form)]
private theorem b2w_scan : scanOk active2 rows.toList 0 b2w b2wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b2w b2wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).1
    (scan_valid_pairs rows active2 b2w b2wq b2w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b3w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,450),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(21,75)]
private def b3wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(450,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r21.form)]
private theorem b3w_scan : scanOk active3 rows.toList 0 b3w b3wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b3w b3wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).1
    (scan_valid_pairs rows active3 b3w b3wq b3w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b4w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,100),(10,150),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(26,300)]
private def b4wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(100,AlphaZeroCrossRowTable.r8.form),(150,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(300,AlphaZeroCrossRowTable.r26.form)]
private theorem b4w_scan : scanOk active4 rows.toList 0 b4w b4wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b4w b4wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).1
    (scan_valid_pairs rows active4 b4w b4wq b4w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b5w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,100),(10,150),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(26,300)]
private def b5wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(100,AlphaZeroCrossRowTable.r8.form),(150,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(300,AlphaZeroCrossRowTable.r26.form)]
private theorem b5w_scan : scanOk active5 rows.toList 0 b5w b5wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b5w b5wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).1
    (scan_valid_pairs rows active5 b5w b5wq b5w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b6w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,100),(10,150),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(26,300)]
private def b6wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(100,AlphaZeroCrossRowTable.r8.form),(150,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(300,AlphaZeroCrossRowTable.r26.form)]
private theorem b6w_scan : scanOk active6 rows.toList 0 b6w b6wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b6w b6wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).1
    (scan_valid_pairs rows active6 b6w b6wq b6w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b7w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,100),(10,150),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(26,300)]
private def b7wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(100,AlphaZeroCrossRowTable.r8.form),(150,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(300,AlphaZeroCrossRowTable.r26.form)]
private theorem b7w_scan : scanOk active7 rows.toList 0 b7w b7wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b7w b7wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).1
    (scan_valid_pairs rows active7 b7w b7wq b7w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b8w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,300),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(27,75)]
private def b8wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(300,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r27.form)]
private theorem b8w_scan : scanOk active8 rows.toList 0 b8w b8wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b8w b8wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).1
    (scan_valid_pairs rows active8 b8w b8wq b8w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b9w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,300),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(27,75)]
private def b9wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(300,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r27.form)]
private theorem b9w_scan : scanOk active9 rows.toList 0 b9w b9wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b9w b9wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).1
    (scan_valid_pairs rows active9 b9w b9wq b9w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b10w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,300),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(27,75)]
private def b10wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(300,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r27.form)]
private theorem b10w_scan : scanOk active10 rows.toList 0 b10w b10wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b10w b10wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).1
    (scan_valid_pairs rows active10 b10w b10wq b10w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b11w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,300),(11,450),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(20,150),(27,75)]
private def b11wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(300,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r20.form),(75,AlphaZeroCrossRowTable.r27.form)]
private theorem b11w_scan : scanOk active11 rows.toList 0 b11w b11wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b11w b11wq 138942098 x hx h (by decide)
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).1
    (scan_valid_pairs rows active11 b11w b11wq b11w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b12w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,225),(11,450),(12,75),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(21,75),(28,150)]
private def b12wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(225,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r21.form),(150,AlphaZeroCrossRowTable.r28.form)]
private theorem b12w_scan : scanOk active12 rows.toList 0 b12w b12wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b12w b12wq 138942023 x hx h (by decide)
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).1
    (scan_valid_pairs rows active12 b12w b12wq b12w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b13w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(10,225),(11,450),(12,75),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(21,75),(28,150)]
private def b13wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(225,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r21.form),(150,AlphaZeroCrossRowTable.r28.form)]
private theorem b13w_scan : scanOk active13 rows.toList 0 b13w b13wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b13w b13wq 138942023 x hx h (by decide)
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).1
    (scan_valid_pairs rows active13 b13w b13wq b13w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b14w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,50),(11,900),(12,150),(13,600),(16,-300),(17,450),(18,50),(19,4),(23,150),(25,75),(28,525)]
private def b14wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(50,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(150,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r23.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b14w_scan : scanOk active14 rows.toList 0 b14w b14wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b14w b14wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).1
    (scan_valid_pairs rows active14 b14w b14wq b14w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b15w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,200),(11,900),(12,75),(13,600),(16,-300),(17,450),(18,50),(19,4),(24,75),(25,75),(28,525)]
private def b15wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(200,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r24.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b15w_scan : scanOk active15 rows.toList 0 b15w b15wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b15w b15wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).1
    (scan_valid_pairs rows active15 b15w b15wq b15w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b16w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,200),(11,975),(12,75),(13,150),(14,600),(15,150),(17,150),(18,50),(19,4),(22,75),(26,600),(28,225)]
private def b16wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(200,AlphaZeroCrossRowTable.r8.form),(975,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(150,AlphaZeroCrossRowTable.r13.form),(600,AlphaZeroCrossRowTable.r14.form),(150,AlphaZeroCrossRowTable.r15.form),(150,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r22.form),(600,AlphaZeroCrossRowTable.r26.form),(225,AlphaZeroCrossRowTable.r28.form)]
private theorem b16w_scan : scanOk active16 rows.toList 0 b16w b16wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b16w b16wq 277884046 x hx h (by decide)
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).1
    (scan_valid_pairs rows active16 b16w b16wq b16w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b17w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,200),(11,975),(12,75),(13,150),(14,600),(15,150),(17,150),(18,50),(19,4),(22,75),(26,600),(28,225)]
private def b17wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(200,AlphaZeroCrossRowTable.r8.form),(975,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(150,AlphaZeroCrossRowTable.r13.form),(600,AlphaZeroCrossRowTable.r14.form),(150,AlphaZeroCrossRowTable.r15.form),(150,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r22.form),(600,AlphaZeroCrossRowTable.r26.form),(225,AlphaZeroCrossRowTable.r28.form)]
private theorem b17w_scan : scanOk active17 rows.toList 0 b17w b17wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b17w b17wq 277884046 x hx h (by decide)
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).1
    (scan_valid_pairs rows active17 b17w b17wq b17w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b18w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,50),(11,900),(12,150),(13,600),(16,-300),(17,450),(18,50),(19,4),(23,150),(25,75),(28,525)]
private def b18wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(50,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(150,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r23.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b18w_scan : scanOk active18 rows.toList 0 b18w b18wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b18w b18wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).1
    (scan_valid_pairs rows active18 b18w b18wq b18w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b19w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,200),(11,900),(12,75),(13,600),(16,-300),(17,450),(18,50),(19,4),(24,75),(25,75),(28,525)]
private def b19wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(200,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r24.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b19w_scan : scanOk active19 rows.toList 0 b19w b19wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b19w b19wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).1
    (scan_valid_pairs rows active19 b19w b19wq b19w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b20w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,75),(11,450),(12,75),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(27,75),(28,150)]
private def b20wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(75,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r27.form),(150,AlphaZeroCrossRowTable.r28.form)]
private theorem b20w_scan : scanOk active20 rows.toList 0 b20w b20wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b20w b20wq 138942023 x hx h (by decide)
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).1
    (scan_valid_pairs rows active20 b20w b20wq b20w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b21w : Weights := [(2,20200),(4,800),(6,-800),(7,1150),(8,25),(9,75),(10,75),(11,450),(12,75),(13,75),(14,300),(15,75),(17,75),(18,25),(19,2),(27,75),(28,150)]
private def b21wq : List (ℤ × Form) := [(20200,AlphaZeroCrossRowTable.r2.form),(800,AlphaZeroCrossRowTable.r4.form),(-800,AlphaZeroCrossRowTable.r6.form),(1150,AlphaZeroCrossRowTable.r7.form),(25,AlphaZeroCrossRowTable.r8.form),(75,AlphaZeroCrossRowTable.r9.form),(75,AlphaZeroCrossRowTable.r10.form),(450,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(75,AlphaZeroCrossRowTable.r13.form),(300,AlphaZeroCrossRowTable.r14.form),(75,AlphaZeroCrossRowTable.r15.form),(75,AlphaZeroCrossRowTable.r17.form),(25,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r27.form),(150,AlphaZeroCrossRowTable.r28.form)]
private theorem b21w_scan : scanOk active21 rows.toList 0 b21w b21wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b21w b21wq 138942023 x hx h (by decide)
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).1
    (scan_valid_pairs rows active21 b21w b21wq b21w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b22w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,50),(11,900),(12,150),(13,600),(16,-300),(17,450),(18,50),(19,4),(23,150),(25,75),(28,525)]
private def b22wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(50,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(150,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(150,AlphaZeroCrossRowTable.r23.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b22w_scan : scanOk active22 rows.toList 0 b22w b22wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b22w b22wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).1
    (scan_valid_pairs rows active22 b22w b22wq b22w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b23w : Weights := [(2,40400),(4,1600),(6,-1600),(7,2300),(8,200),(11,900),(12,75),(13,600),(16,-300),(17,450),(18,50),(19,4),(24,75),(25,75),(28,525)]
private def b23wq : List (ℤ × Form) := [(40400,AlphaZeroCrossRowTable.r2.form),(1600,AlphaZeroCrossRowTable.r4.form),(-1600,AlphaZeroCrossRowTable.r6.form),(2300,AlphaZeroCrossRowTable.r7.form),(200,AlphaZeroCrossRowTable.r8.form),(900,AlphaZeroCrossRowTable.r11.form),(75,AlphaZeroCrossRowTable.r12.form),(600,AlphaZeroCrossRowTable.r13.form),(-300,AlphaZeroCrossRowTable.r16.form),(450,AlphaZeroCrossRowTable.r17.form),(50,AlphaZeroCrossRowTable.r18.form),(4,AlphaZeroCrossRowTable.r19.form),(75,AlphaZeroCrossRowTable.r24.form),(75,AlphaZeroCrossRowTable.r25.form),(525,AlphaZeroCrossRowTable.r28.form)]
private theorem b23w_scan : scanOk active23 rows.toList 0 b23w b23wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b23w b23wq 277884196 x hx h (by decide)
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).1
    (scan_valid_pairs rows active23 b23w b23wq b23w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b24w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,3582),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(21,597),(29,16)]
private def b24wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(3582,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b24w_scan : scanOk active24 rows.toList 0 b24w b24wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b24w b24wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).1
    (scan_valid_pairs rows active24 b24w b24wq b24w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b25w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,3582),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(21,597),(29,16)]
private def b25wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(3582,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b25w_scan : scanOk active25 rows.toList 0 b25w b25wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b25w b25wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).1
    (scan_valid_pairs rows active25 b25w b25wq b25w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b26w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,3582),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(21,597),(29,16)]
private def b26wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(3582,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b26w_scan : scanOk active26 rows.toList 0 b26w b26wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b26w b26wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).1
    (scan_valid_pairs rows active26 b26w b26wq b26w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b27w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,3582),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(21,597),(29,16)]
private def b27wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(3582,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b27w_scan : scanOk active27 rows.toList 0 b27w b27wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b27w b27wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).1
    (scan_valid_pairs rows active27 b27w b27wq b27w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b28w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,796),(10,1194),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(26,2388),(29,16)]
private def b28wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(796,AlphaZeroCrossRowTable.r8.form),(1194,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(2388,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b28w_scan : scanOk active28 rows.toList 0 b28w b28wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b28w b28wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).1
    (scan_valid_pairs rows active28 b28w b28wq b28w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b29w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,796),(10,1194),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(26,2388),(29,16)]
private def b29wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(796,AlphaZeroCrossRowTable.r8.form),(1194,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(2388,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b29w_scan : scanOk active29 rows.toList 0 b29w b29wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b29w b29wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).1
    (scan_valid_pairs rows active29 b29w b29wq b29w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b30w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,796),(10,1194),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(26,2388),(29,16)]
private def b30wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(796,AlphaZeroCrossRowTable.r8.form),(1194,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(2388,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b30w_scan : scanOk active30 rows.toList 0 b30w b30wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b30w b30wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).1
    (scan_valid_pairs rows active30 b30w b30wq b30w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b31w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,796),(10,1194),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(26,2388),(29,16)]
private def b31wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(796,AlphaZeroCrossRowTable.r8.form),(1194,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(2388,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b31w_scan : scanOk active31 rows.toList 0 b31w b31wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b31w b31wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).1
    (scan_valid_pairs rows active31 b31w b31wq b31w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b32w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,2388),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(27,597),(29,16)]
private def b32wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(2388,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b32w_scan : scanOk active32 rows.toList 0 b32w b32wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b32w b32wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).1
    (scan_valid_pairs rows active32 b32w b32wq b32w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b33w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,2388),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(27,597),(29,16)]
private def b33wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(2388,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b33w_scan : scanOk active33 rows.toList 0 b33w b33wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b33w b33wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).1
    (scan_valid_pairs rows active33 b33w b33wq b33w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b34w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,2388),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(27,597),(29,16)]
private def b34wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(2388,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b34w_scan : scanOk active34 rows.toList 0 b34w b34wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b34w b34wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).1
    (scan_valid_pairs rows active34 b34w b34wq b34w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b35w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,2388),(11,3582),(13,597),(14,2388),(15,597),(17,597),(18,199),(20,1194),(27,597),(29,16)]
private def b35wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(2388,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r20.form),(597,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b35w_scan : scanOk active35 rows.toList 0 b35w b35wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b35w b35wq 1111957352 x hx h (by decide)
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).1
    (scan_valid_pairs rows active35 b35w b35wq b35w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b36w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,1791),(11,3582),(12,597),(13,597),(14,2388),(15,597),(17,597),(18,199),(21,597),(28,1194),(29,16)]
private def b36wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(1791,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r21.form),(1194,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b36w_scan : scanOk active36 rows.toList 0 b36w b36wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b36w b36wq 1111956755 x hx h (by decide)
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).1
    (scan_valid_pairs rows active36 b36w b36wq b36w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b37w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(10,1791),(11,3582),(12,597),(13,597),(14,2388),(15,597),(17,597),(18,199),(21,597),(28,1194),(29,16)]
private def b37wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(1791,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r21.form),(1194,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b37w_scan : scanOk active37 rows.toList 0 b37w b37wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b37w b37wq 1111956755 x hx h (by decide)
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).1
    (scan_valid_pairs rows active37 b37w b37wq b37w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b38w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,398),(11,7164),(12,1194),(13,4776),(16,-2388),(17,3582),(18,398),(23,1194),(25,597),(28,4179),(29,32)]
private def b38wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(398,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(1194,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r23.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b38w_scan : scanOk active38 rows.toList 0 b38w b38wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b38w b38wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).1
    (scan_valid_pairs rows active38 b38w b38wq b38w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b39w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,1592),(11,7164),(12,597),(13,4776),(16,-2388),(17,3582),(18,398),(24,597),(25,597),(28,4179),(29,32)]
private def b39wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(1592,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r24.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b39w_scan : scanOk active39 rows.toList 0 b39w b39wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b39w b39wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).1
    (scan_valid_pairs rows active39 b39w b39wq b39w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b40w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,1592),(11,7761),(12,597),(13,1194),(14,4776),(15,1194),(17,1194),(18,398),(22,597),(26,4776),(28,1791),(29,32)]
private def b40wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(1592,AlphaZeroCrossRowTable.r8.form),(7761,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(1194,AlphaZeroCrossRowTable.r13.form),(4776,AlphaZeroCrossRowTable.r14.form),(1194,AlphaZeroCrossRowTable.r15.form),(1194,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r22.form),(4776,AlphaZeroCrossRowTable.r26.form),(1791,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b40w_scan : scanOk active40 rows.toList 0 b40w b40wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b40w b40wq 2223913510 x hx h (by decide)
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).1
    (scan_valid_pairs rows active40 b40w b40wq b40w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b41w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,1592),(11,7761),(12,597),(13,1194),(14,4776),(15,1194),(17,1194),(18,398),(22,597),(26,4776),(28,1791),(29,32)]
private def b41wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(1592,AlphaZeroCrossRowTable.r8.form),(7761,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(1194,AlphaZeroCrossRowTable.r13.form),(4776,AlphaZeroCrossRowTable.r14.form),(1194,AlphaZeroCrossRowTable.r15.form),(1194,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r22.form),(4776,AlphaZeroCrossRowTable.r26.form),(1791,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b41w_scan : scanOk active41 rows.toList 0 b41w b41wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b41w b41wq 2223913510 x hx h (by decide)
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).1
    (scan_valid_pairs rows active41 b41w b41wq b41w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b42w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,398),(11,7164),(12,1194),(13,4776),(16,-2388),(17,3582),(18,398),(23,1194),(25,597),(28,4179),(29,32)]
private def b42wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(398,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(1194,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r23.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b42w_scan : scanOk active42 rows.toList 0 b42w b42wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b42w b42wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).1
    (scan_valid_pairs rows active42 b42w b42wq b42w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b43w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,1592),(11,7164),(12,597),(13,4776),(16,-2388),(17,3582),(18,398),(24,597),(25,597),(28,4179),(29,32)]
private def b43wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(1592,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r24.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b43w_scan : scanOk active43 rows.toList 0 b43w b43wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b43w b43wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).1
    (scan_valid_pairs rows active43 b43w b43wq b43w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b44w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,597),(11,3582),(12,597),(13,597),(14,2388),(15,597),(17,597),(18,199),(27,597),(28,1194),(29,16)]
private def b44wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(597,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r27.form),(1194,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b44w_scan : scanOk active44 rows.toList 0 b44w b44wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b44w b44wq 1111956755 x hx h (by decide)
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).1
    (scan_valid_pairs rows active44 b44w b44wq b44w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b45w : Weights := [(2,161528),(4,6400),(5,16),(6,-6400),(7,9170),(8,199),(9,597),(10,597),(11,3582),(12,597),(13,597),(14,2388),(15,597),(17,597),(18,199),(27,597),(28,1194),(29,16)]
private def b45wq : List (ℤ × Form) := [(161528,AlphaZeroCrossRowTable.r2.form),(6400,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-6400,AlphaZeroCrossRowTable.r6.form),(9170,AlphaZeroCrossRowTable.r7.form),(199,AlphaZeroCrossRowTable.r8.form),(597,AlphaZeroCrossRowTable.r9.form),(597,AlphaZeroCrossRowTable.r10.form),(3582,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(597,AlphaZeroCrossRowTable.r13.form),(2388,AlphaZeroCrossRowTable.r14.form),(597,AlphaZeroCrossRowTable.r15.form),(597,AlphaZeroCrossRowTable.r17.form),(199,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r27.form),(1194,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b45w_scan : scanOk active45 rows.toList 0 b45w b45wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b45w b45wq 1111956755 x hx h (by decide)
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).1
    (scan_valid_pairs rows active45 b45w b45wq b45w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b46w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,398),(11,7164),(12,1194),(13,4776),(16,-2388),(17,3582),(18,398),(23,1194),(25,597),(28,4179),(29,32)]
private def b46wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(398,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(1194,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(1194,AlphaZeroCrossRowTable.r23.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b46w_scan : scanOk active46 rows.toList 0 b46w b46wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b46w b46wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).1
    (scan_valid_pairs rows active46 b46w b46wq b46w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b47w : Weights := [(2,323056),(4,12800),(5,32),(6,-12800),(7,18340),(8,1592),(11,7164),(12,597),(13,4776),(16,-2388),(17,3582),(18,398),(24,597),(25,597),(28,4179),(29,32)]
private def b47wq : List (ℤ × Form) := [(323056,AlphaZeroCrossRowTable.r2.form),(12800,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-12800,AlphaZeroCrossRowTable.r6.form),(18340,AlphaZeroCrossRowTable.r7.form),(1592,AlphaZeroCrossRowTable.r8.form),(7164,AlphaZeroCrossRowTable.r11.form),(597,AlphaZeroCrossRowTable.r12.form),(4776,AlphaZeroCrossRowTable.r13.form),(-2388,AlphaZeroCrossRowTable.r16.form),(3582,AlphaZeroCrossRowTable.r17.form),(398,AlphaZeroCrossRowTable.r18.form),(597,AlphaZeroCrossRowTable.r24.form),(597,AlphaZeroCrossRowTable.r25.form),(4179,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b47w_scan : scanOk active47 rows.toList 0 b47w b47wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b47w b47wq 2223914704 x hx h (by decide)
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).1
    (scan_valid_pairs rows active47 b47w b47wq b47w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b48w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,1080196746372676332),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(21,180032791062112722),(30,23)]
private def b48wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b48w_scan : scanOk active48 rows.toList 0 b48w b48wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b48w b48wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).1
    (scan_valid_pairs rows active48 b48w b48wq b48w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b49w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,1080196746372676332),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(21,180032791062112722),(30,23)]
private def b49wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b49w_scan : scanOk active49 rows.toList 0 b49w b49wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b49w b49wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).1
    (scan_valid_pairs rows active49 b49w b49wq b49w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b50w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,1080196746372676332),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(21,180032791062112722),(30,23)]
private def b50wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b50w_scan : scanOk active50 rows.toList 0 b50w b50wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b50w b50wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).1
    (scan_valid_pairs rows active50 b50w b50wq b50w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b51w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,1080196746372676332),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(21,180032791062112722),(30,23)]
private def b51wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b51w_scan : scanOk active51 rows.toList 0 b51w b51wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b51w b51wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).1
    (scan_valid_pairs rows active51 b51w b51wq b51w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b52w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(10,360065582124225444),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(26,720131164248450888),(30,23)]
private def b52wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(360065582124225444,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b52w_scan : scanOk active52 rows.toList 0 b52w b52wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b52w b52wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).1
    (scan_valid_pairs rows active52 b52w b52wq b52w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b53w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(10,360065582124225444),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(26,720131164248450888),(30,23)]
private def b53wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(360065582124225444,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b53w_scan : scanOk active53 rows.toList 0 b53w b53wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b53w b53wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).1
    (scan_valid_pairs rows active53 b53w b53wq b53w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b54w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(10,360065582124225444),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(26,720131164248450888),(30,23)]
private def b54wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(360065582124225444,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b54w_scan : scanOk active54 rows.toList 0 b54w b54wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b54w b54wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).1
    (scan_valid_pairs rows active54 b54w b54wq b54w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b55w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(10,360065582124225444),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(26,720131164248450888),(30,23)]
private def b55wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(360065582124225444,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b55w_scan : scanOk active55 rows.toList 0 b55w b55wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b55w b55wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).1
    (scan_valid_pairs rows active55 b55w b55wq b55w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b56w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,720131164248450888),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(27,180032791062112722),(30,23)]
private def b56wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(720131164248450888,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b56w_scan : scanOk active56 rows.toList 0 b56w b56wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b56w b56wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).1
    (scan_valid_pairs rows active56 b56w b56wq b56w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b57w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,720131164248450888),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(27,180032791062112722),(30,23)]
private def b57wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(720131164248450888,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b57w_scan : scanOk active57 rows.toList 0 b57w b57wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b57w b57wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).1
    (scan_valid_pairs rows active57 b57w b57wq b57w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b58w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,720131164248450888),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(27,180032791062112722),(30,23)]
private def b58wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(720131164248450888,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b58w_scan : scanOk active58 rows.toList 0 b58w b58wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b58w b58wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).1
    (scan_valid_pairs rows active58 b58w b58wq b58w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b59w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,720131164248450888),(11,1080196746372676332),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(20,360065582124225444),(27,180032791062112722),(30,23)]
private def b59wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(720131164248450888,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(360065582124225444,AlphaZeroCrossRowTable.r20.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b59w_scan : scanOk active59 rows.toList 0 b59w b59wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b59w b59wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).1
    (scan_valid_pairs rows active59 b59w b59wq b59w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b60w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,540098373186338166),(11,1080196746372676332),(12,180032791062112722),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(21,180032791062112722),(28,360065582124225444),(30,23)]
private def b60wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(540098373186338166,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(360065582124225444,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b60w_scan : scanOk active60 rows.toList 0 b60w b60wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b60w b60wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).1
    (scan_valid_pairs rows active60 b60w b60wq b60w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b61w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(10,540098373186338166),(11,1080196746372676332),(12,180032791062112722),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(21,180032791062112722),(28,360065582124225444),(30,23)]
private def b61wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(540098373186338166,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r21.form),(360065582124225444,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b61w_scan : scanOk active61 rows.toList 0 b61w b61wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b61w b61wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).1
    (scan_valid_pairs rows active61 b61w b61wq b61w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b62w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(11,1080196746372676332),(12,180032791062112722),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(23,180032791062112722),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b62wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r23.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b62w_scan : scanOk active62 rows.toList 0 b62w b62wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b62w b62wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).1
    (scan_valid_pairs rows active62 b62w b62wq b62w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b63w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(11,1080196746372676332),(12,90016395531056361),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(24,90016395531056361),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b63wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(90016395531056361,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(90016395531056361,AlphaZeroCrossRowTable.r24.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b63w_scan : scanOk active63 rows.toList 0 b63w b63wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b63w b63wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).1
    (scan_valid_pairs rows active63 b63w b63wq b63w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b64w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(11,1170213141903732693),(12,90016395531056361),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(22,90016395531056361),(26,720131164248450888),(28,270049186593169083),(30,23)]
private def b64wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(1170213141903732693,AlphaZeroCrossRowTable.r11.form),(90016395531056361,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(90016395531056361,AlphaZeroCrossRowTable.r22.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(270049186593169083,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b64w_scan : scanOk active64 rows.toList 0 b64w b64wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b64w b64wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).1
    (scan_valid_pairs rows active64 b64w b64wq b64w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b65w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(11,1170213141903732693),(12,90016395531056361),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(22,90016395531056361),(26,720131164248450888),(28,270049186593169083),(30,23)]
private def b65wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(1170213141903732693,AlphaZeroCrossRowTable.r11.form),(90016395531056361,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(90016395531056361,AlphaZeroCrossRowTable.r22.form),(720131164248450888,AlphaZeroCrossRowTable.r26.form),(270049186593169083,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b65w_scan : scanOk active65 rows.toList 0 b65w b65wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b65w b65wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).1
    (scan_valid_pairs rows active65 b65w b65wq b65w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b66w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(11,1080196746372676332),(12,180032791062112722),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(23,180032791062112722),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b66wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r23.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b66w_scan : scanOk active66 rows.toList 0 b66w b66wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b66w b66wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).1
    (scan_valid_pairs rows active66 b66w b66wq b66w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b67w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(11,1080196746372676332),(12,90016395531056361),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(24,90016395531056361),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b67wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(90016395531056361,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(90016395531056361,AlphaZeroCrossRowTable.r24.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b67w_scan : scanOk active67 rows.toList 0 b67w b67wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b67w b67wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).1
    (scan_valid_pairs rows active67 b67w b67wq b67w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b68w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,180032791062112722),(11,1080196746372676332),(12,180032791062112722),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(27,180032791062112722),(28,360065582124225444),(30,23)]
private def b68wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(180032791062112722,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(360065582124225444,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b68w_scan : scanOk active68 rows.toList 0 b68w b68wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b68w b68wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).1
    (scan_valid_pairs rows active68 b68w b68wq b68w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b69w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(9,180032791062112722),(10,180032791062112722),(11,1080196746372676332),(12,180032791062112722),(13,180032791062112722),(14,720131164248450888),(15,180032791062112722),(17,180032791062112722),(18,60010930354037574),(27,180032791062112722),(28,360065582124225444),(30,23)]
private def b69wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(180032791062112722,AlphaZeroCrossRowTable.r9.form),(180032791062112722,AlphaZeroCrossRowTable.r10.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(180032791062112722,AlphaZeroCrossRowTable.r13.form),(720131164248450888,AlphaZeroCrossRowTable.r14.form),(180032791062112722,AlphaZeroCrossRowTable.r15.form),(180032791062112722,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r27.form),(360065582124225444,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b69w_scan : scanOk active69 rows.toList 0 b69w b69wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b69w b69wq 954563558302422746270 x hx h (by decide)
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).1
    (scan_valid_pairs rows active69 b69w b69wq b69w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b70w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,60010930354037574),(11,1080196746372676332),(12,180032791062112722),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(23,180032791062112722),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b70wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(60010930354037574,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(180032791062112722,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(180032791062112722,AlphaZeroCrossRowTable.r23.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b70w_scan : scanOk active70 rows.toList 0 b70w b70wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b70w b70wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).1
    (scan_valid_pairs rows active70 b70w b70wq b70w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b71w : Weights := [(0,3948823773329362068),(1,173920769455231668),(2,1691526448737070620),(3,4712524818200),(5,-2760502796285728404),(6,3600655821242254440),(8,240043721416150296),(11,1080196746372676332),(12,90016395531056361),(13,720131164248450888),(16,-360065582124225444),(17,540098373186338166),(18,60010930354037574),(24,90016395531056361),(25,90016395531056361),(28,630114768717394527),(30,23)]
private def b71wq : List (ℤ × Form) := [(3948823773329362068,AlphaZeroCrossRowTable.r0.form),(173920769455231668,AlphaZeroCrossRowTable.r1.form),(1691526448737070620,AlphaZeroCrossRowTable.r2.form),(4712524818200,AlphaZeroCrossRowTable.r3.form),(-2760502796285728404,AlphaZeroCrossRowTable.r5.form),(3600655821242254440,AlphaZeroCrossRowTable.r6.form),(240043721416150296,AlphaZeroCrossRowTable.r8.form),(1080196746372676332,AlphaZeroCrossRowTable.r11.form),(90016395531056361,AlphaZeroCrossRowTable.r12.form),(720131164248450888,AlphaZeroCrossRowTable.r13.form),(-360065582124225444,AlphaZeroCrossRowTable.r16.form),(540098373186338166,AlphaZeroCrossRowTable.r17.form),(60010930354037574,AlphaZeroCrossRowTable.r18.form),(90016395531056361,AlphaZeroCrossRowTable.r24.form),(90016395531056361,AlphaZeroCrossRowTable.r25.form),(630114768717394527,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b71w_scan : scanOk active71 rows.toList 0 b71w b71wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b71w b71wq 954743591093484858992 x hx h (by decide)
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).1
    (scan_valid_pairs rows active71 b71w b71wq b71w_scan).2
    (by decide +kernel)
end case71
namespace case72
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active72 i = true → Holds x i
private def b72w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,2160393344396565606),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(21,360065557399427601),(31,46)]
private def b72wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(2160393344396565606,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b72w_scan : scanOk active72 rows.toList 0 b72w b72wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active72 b72w b72wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active72 b72w b72wq b72w_scan).1
    (scan_valid_pairs rows active72 b72w b72wq b72w_scan).2
    (by decide +kernel)
end case72
namespace case73
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active73 i = true → Holds x i
private def b73w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,2160393344396565606),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(21,360065557399427601),(31,46)]
private def b73wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(2160393344396565606,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b73w_scan : scanOk active73 rows.toList 0 b73w b73wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active73 b73w b73wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active73 b73w b73wq b73w_scan).1
    (scan_valid_pairs rows active73 b73w b73wq b73w_scan).2
    (by decide +kernel)
end case73
namespace case74
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active74 i = true → Holds x i
private def b74w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,2160393344396565606),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(21,360065557399427601),(31,46)]
private def b74wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(2160393344396565606,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b74w_scan : scanOk active74 rows.toList 0 b74w b74wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active74 b74w b74wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active74 b74w b74wq b74w_scan).1
    (scan_valid_pairs rows active74 b74w b74wq b74w_scan).2
    (by decide +kernel)
end case74
namespace case75
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active75 i = true → Holds x i
private def b75w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,2160393344396565606),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(21,360065557399427601),(31,46)]
private def b75wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(2160393344396565606,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b75w_scan : scanOk active75 rows.toList 0 b75w b75wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active75 b75w b75wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active75 b75w b75wq b75w_scan).1
    (scan_valid_pairs rows active75 b75w b75wq b75w_scan).2
    (by decide +kernel)
end case75
namespace case76
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active76 i = true → Holds x i
private def b76w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,480087409865903468),(10,720131114798855202),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(26,1440262229597710404),(31,46)]
private def b76wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(480087409865903468,AlphaZeroCrossRowTable.r8.form),(720131114798855202,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(1440262229597710404,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b76w_scan : scanOk active76 rows.toList 0 b76w b76wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active76 b76w b76wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active76 b76w b76wq b76w_scan).1
    (scan_valid_pairs rows active76 b76w b76wq b76w_scan).2
    (by decide +kernel)
end case76
namespace case77
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active77 i = true → Holds x i
private def b77w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,480087409865903468),(10,720131114798855202),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(26,1440262229597710404),(31,46)]
private def b77wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(480087409865903468,AlphaZeroCrossRowTable.r8.form),(720131114798855202,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(1440262229597710404,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b77w_scan : scanOk active77 rows.toList 0 b77w b77wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active77 b77w b77wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active77 b77w b77wq b77w_scan).1
    (scan_valid_pairs rows active77 b77w b77wq b77w_scan).2
    (by decide +kernel)
end case77
namespace case78
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active78 i = true → Holds x i
private def b78w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,480087409865903468),(10,720131114798855202),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(26,1440262229597710404),(31,46)]
private def b78wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(480087409865903468,AlphaZeroCrossRowTable.r8.form),(720131114798855202,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(1440262229597710404,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b78w_scan : scanOk active78 rows.toList 0 b78w b78wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active78 b78w b78wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active78 b78w b78wq b78w_scan).1
    (scan_valid_pairs rows active78 b78w b78wq b78w_scan).2
    (by decide +kernel)
end case78
namespace case79
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active79 i = true → Holds x i
private def b79w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,480087409865903468),(10,720131114798855202),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(26,1440262229597710404),(31,46)]
private def b79wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(480087409865903468,AlphaZeroCrossRowTable.r8.form),(720131114798855202,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(1440262229597710404,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b79w_scan : scanOk active79 rows.toList 0 b79w b79wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active79 b79w b79wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active79 b79w b79wq b79w_scan).1
    (scan_valid_pairs rows active79 b79w b79wq b79w_scan).2
    (by decide +kernel)
end case79
namespace case80
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active80 i = true → Holds x i
private def b80w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,1440262229597710404),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(27,360065557399427601),(31,46)]
private def b80wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(1440262229597710404,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b80w_scan : scanOk active80 rows.toList 0 b80w b80wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active80 b80w b80wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active80 b80w b80wq b80w_scan).1
    (scan_valid_pairs rows active80 b80w b80wq b80w_scan).2
    (by decide +kernel)
end case80
namespace case81
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active81 i = true → Holds x i
private def b81w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,1440262229597710404),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(27,360065557399427601),(31,46)]
private def b81wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(1440262229597710404,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b81w_scan : scanOk active81 rows.toList 0 b81w b81wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active81 b81w b81wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active81 b81w b81wq b81w_scan).1
    (scan_valid_pairs rows active81 b81w b81wq b81w_scan).2
    (by decide +kernel)
end case81
namespace case82
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active82 i = true → Holds x i
private def b82w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,1440262229597710404),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(27,360065557399427601),(31,46)]
private def b82wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(1440262229597710404,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b82w_scan : scanOk active82 rows.toList 0 b82w b82wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active82 b82w b82wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active82 b82w b82wq b82w_scan).1
    (scan_valid_pairs rows active82 b82w b82wq b82w_scan).2
    (by decide +kernel)
end case82
namespace case83
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active83 i = true → Holds x i
private def b83w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,1440262229597710404),(11,2160393344396565606),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(20,720131114798855202),(27,360065557399427601),(31,46)]
private def b83wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(1440262229597710404,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r20.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b83w_scan : scanOk active83 rows.toList 0 b83w b83wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active83 b83w b83wq 2043055691148705632134 x hx h (by decide)
    (scan_valid_pairs rows active83 b83w b83wq b83w_scan).1
    (scan_valid_pairs rows active83 b83w b83wq b83w_scan).2
    (by decide +kernel)
end case83
namespace case84
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active84 i = true → Holds x i
private def b84w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,1080196672198282803),(11,2160393344396565606),(12,360065557399427601),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(21,360065557399427601),(28,720131114798855202),(31,46)]
private def b84wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(1080196672198282803,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(720131114798855202,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b84w_scan : scanOk active84 rows.toList 0 b84w b84wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active84 b84w b84wq 2042695625591306204533 x hx h (by decide)
    (scan_valid_pairs rows active84 b84w b84wq b84w_scan).1
    (scan_valid_pairs rows active84 b84w b84wq b84w_scan).2
    (by decide +kernel)
end case84
namespace case85
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active85 i = true → Holds x i
private def b85w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(10,1080196672198282803),(11,2160393344396565606),(12,360065557399427601),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(21,360065557399427601),(28,720131114798855202),(31,46)]
private def b85wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(1080196672198282803,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r21.form),(720131114798855202,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b85w_scan : scanOk active85 rows.toList 0 b85w b85wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active85 b85w b85wq 2042695625591306204533 x hx h (by decide)
    (scan_valid_pairs rows active85 b85w b85wq b85w_scan).1
    (scan_valid_pairs rows active85 b85w b85wq b85w_scan).2
    (by decide +kernel)
end case85
namespace case86
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active86 i = true → Holds x i
private def b86w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,240043704932951734),(11,4320786688793131212),(12,720131114798855202),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(23,720131114798855202),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b86wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(240043704932951734,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(720131114798855202,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r23.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b86w_scan : scanOk active86 rows.toList 0 b86w b86wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active86 b86w b86wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active86 b86w b86wq b86w_scan).1
    (scan_valid_pairs rows active86 b86w b86wq b86w_scan).2
    (by decide +kernel)
end case86
namespace case87
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active87 i = true → Holds x i
private def b87w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,960174819731806936),(11,4320786688793131212),(12,360065557399427601),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(24,360065557399427601),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b87wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(960174819731806936,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r24.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b87w_scan : scanOk active87 rows.toList 0 b87w b87wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active87 b87w b87wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active87 b87w b87wq b87w_scan).1
    (scan_valid_pairs rows active87 b87w b87wq b87w_scan).2
    (by decide +kernel)
end case87
namespace case88
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active88 i = true → Holds x i
private def b88w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,960174819731806936),(11,4680852246192558813),(12,360065557399427601),(13,720131114798855202),(14,2880524459195420808),(15,720131114798855202),(17,720131114798855202),(18,240043704932951734),(22,360065557399427601),(26,2880524459195420808),(28,1080196672198282803),(31,92)]
private def b88wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(960174819731806936,AlphaZeroCrossRowTable.r8.form),(4680852246192558813,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(720131114798855202,AlphaZeroCrossRowTable.r13.form),(2880524459195420808,AlphaZeroCrossRowTable.r14.form),(720131114798855202,AlphaZeroCrossRowTable.r15.form),(720131114798855202,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r22.form),(2880524459195420808,AlphaZeroCrossRowTable.r26.form),(1080196672198282803,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b88w_scan : scanOk active88 rows.toList 0 b88w b88wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active88 b88w b88wq 4085391251182612409066 x hx h (by decide)
    (scan_valid_pairs rows active88 b88w b88wq b88w_scan).1
    (scan_valid_pairs rows active88 b88w b88wq b88w_scan).2
    (by decide +kernel)
end case88
namespace case89
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active89 i = true → Holds x i
private def b89w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,960174819731806936),(11,4680852246192558813),(12,360065557399427601),(13,720131114798855202),(14,2880524459195420808),(15,720131114798855202),(17,720131114798855202),(18,240043704932951734),(22,360065557399427601),(26,2880524459195420808),(28,1080196672198282803),(31,92)]
private def b89wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(960174819731806936,AlphaZeroCrossRowTable.r8.form),(4680852246192558813,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(720131114798855202,AlphaZeroCrossRowTable.r13.form),(2880524459195420808,AlphaZeroCrossRowTable.r14.form),(720131114798855202,AlphaZeroCrossRowTable.r15.form),(720131114798855202,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r22.form),(2880524459195420808,AlphaZeroCrossRowTable.r26.form),(1080196672198282803,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b89w_scan : scanOk active89 rows.toList 0 b89w b89wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active89 b89w b89wq 4085391251182612409066 x hx h (by decide)
    (scan_valid_pairs rows active89 b89w b89wq b89w_scan).1
    (scan_valid_pairs rows active89 b89w b89wq b89w_scan).2
    (by decide +kernel)
end case89
namespace case90
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active90 i = true → Holds x i
private def b90w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,240043704932951734),(11,4320786688793131212),(12,720131114798855202),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(23,720131114798855202),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b90wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(240043704932951734,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(720131114798855202,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r23.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b90w_scan : scanOk active90 rows.toList 0 b90w b90wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active90 b90w b90wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active90 b90w b90wq b90w_scan).1
    (scan_valid_pairs rows active90 b90w b90wq b90w_scan).2
    (by decide +kernel)
end case90
namespace case91
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active91 i = true → Holds x i
private def b91w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,960174819731806936),(11,4320786688793131212),(12,360065557399427601),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(24,360065557399427601),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b91wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(960174819731806936,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r24.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b91w_scan : scanOk active91 rows.toList 0 b91w b91wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active91 b91w b91wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active91 b91w b91wq b91w_scan).1
    (scan_valid_pairs rows active91 b91w b91wq b91w_scan).2
    (by decide +kernel)
end case91
namespace case92
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active92 i = true → Holds x i
private def b92w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,360065557399427601),(11,2160393344396565606),(12,360065557399427601),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(27,360065557399427601),(28,720131114798855202),(31,46)]
private def b92wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(360065557399427601,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(720131114798855202,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b92w_scan : scanOk active92 rows.toList 0 b92w b92wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active92 b92w b92wq 2042695625591306204533 x hx h (by decide)
    (scan_valid_pairs rows active92 b92w b92wq b92w_scan).1
    (scan_valid_pairs rows active92 b92w b92wq b92w_scan).2
    (by decide +kernel)
end case92
namespace case93
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active93 i = true → Holds x i
private def b93w : Weights := [(0,7897657932784350320),(1,347852443460468720),(2,3383670307548134360),(3,20353482588800),(5,-5521005213457889882),(6,7201311147988552020),(8,120021852466475867),(9,360065557399427601),(10,360065557399427601),(11,2160393344396565606),(12,360065557399427601),(13,360065557399427601),(14,1440262229597710404),(15,360065557399427601),(17,360065557399427601),(18,120021852466475867),(27,360065557399427601),(28,720131114798855202),(31,46)]
private def b93wq : List (ℤ × Form) := [(7897657932784350320,AlphaZeroCrossRowTable.r0.form),(347852443460468720,AlphaZeroCrossRowTable.r1.form),(3383670307548134360,AlphaZeroCrossRowTable.r2.form),(20353482588800,AlphaZeroCrossRowTable.r3.form),(-5521005213457889882,AlphaZeroCrossRowTable.r5.form),(7201311147988552020,AlphaZeroCrossRowTable.r6.form),(120021852466475867,AlphaZeroCrossRowTable.r8.form),(360065557399427601,AlphaZeroCrossRowTable.r9.form),(360065557399427601,AlphaZeroCrossRowTable.r10.form),(2160393344396565606,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(360065557399427601,AlphaZeroCrossRowTable.r13.form),(1440262229597710404,AlphaZeroCrossRowTable.r14.form),(360065557399427601,AlphaZeroCrossRowTable.r15.form),(360065557399427601,AlphaZeroCrossRowTable.r17.form),(120021852466475867,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r27.form),(720131114798855202,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r31.form)]
private theorem b93w_scan : scanOk active93 rows.toList 0 b93w b93wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active93 b93w b93wq 2042695625591306204533 x hx h (by decide)
    (scan_valid_pairs rows active93 b93w b93wq b93w_scan).1
    (scan_valid_pairs rows active93 b93w b93wq b93w_scan).2
    (by decide +kernel)
end case93
namespace case94
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active94 i = true → Holds x i
private def b94w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,240043704932951734),(11,4320786688793131212),(12,720131114798855202),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(23,720131114798855202),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b94wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(240043704932951734,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(720131114798855202,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(720131114798855202,AlphaZeroCrossRowTable.r23.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b94w_scan : scanOk active94 rows.toList 0 b94w b94wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active94 b94w b94wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active94 b94w b94wq b94w_scan).1
    (scan_valid_pairs rows active94 b94w b94wq b94w_scan).2
    (by decide +kernel)
end case94
namespace case95
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active95 i = true → Holds x i
private def b95w : Weights := [(0,15795315865568700640),(1,695704886920937440),(2,6767340615096268720),(3,40706965177600),(5,-11042010426915779764),(6,14402622295977104040),(8,960174819731806936),(11,4320786688793131212),(12,360065557399427601),(13,2880524459195420808),(16,-1440262229597710404),(17,2160393344396565606),(18,240043704932951734),(24,360065557399427601),(25,360065557399427601),(28,2520458901795993207),(31,92)]
private def b95wq : List (ℤ × Form) := [(15795315865568700640,AlphaZeroCrossRowTable.r0.form),(695704886920937440,AlphaZeroCrossRowTable.r1.form),(6767340615096268720,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010426915779764,AlphaZeroCrossRowTable.r5.form),(14402622295977104040,AlphaZeroCrossRowTable.r6.form),(960174819731806936,AlphaZeroCrossRowTable.r8.form),(4320786688793131212,AlphaZeroCrossRowTable.r11.form),(360065557399427601,AlphaZeroCrossRowTable.r12.form),(2880524459195420808,AlphaZeroCrossRowTable.r13.form),(-1440262229597710404,AlphaZeroCrossRowTable.r16.form),(2160393344396565606,AlphaZeroCrossRowTable.r17.form),(240043704932951734,AlphaZeroCrossRowTable.r18.form),(360065557399427601,AlphaZeroCrossRowTable.r24.form),(360065557399427601,AlphaZeroCrossRowTable.r25.form),(2520458901795993207,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r31.form)]
private theorem b95w_scan : scanOk active95 rows.toList 0 b95w b95wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active95 b95w b95wq 4086111382297411264268 x hx h (by decide)
    (scan_valid_pairs rows active95 b95w b95wq b95w_scan).1
    (scan_valid_pairs rows active95 b95w b95wq b95w_scan).2
    (by decide +kernel)
end case95
namespace case96
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active96 i = true → Holds x i
private def b96w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,4320786984050425842),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(21,720131164008404307),(32,46)]
private def b96wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(4320786984050425842,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b96w_scan : scanOk active96 rows.toList 0 b96w b96wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active96 b96w b96wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active96 b96w b96wq b96w_scan).1
    (scan_valid_pairs rows active96 b96w b96wq b96w_scan).2
    (by decide +kernel)
end case96
namespace case97
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active97 i = true → Holds x i
private def b97w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,4320786984050425842),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(21,720131164008404307),(32,46)]
private def b97wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(4320786984050425842,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b97w_scan : scanOk active97 rows.toList 0 b97w b97wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active97 b97w b97wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active97 b97w b97wq b97w_scan).1
    (scan_valid_pairs rows active97 b97w b97wq b97w_scan).2
    (by decide +kernel)
end case97
namespace case98
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active98 i = true → Holds x i
private def b98w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,4320786984050425842),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(21,720131164008404307),(32,46)]
private def b98wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(4320786984050425842,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b98w_scan : scanOk active98 rows.toList 0 b98w b98wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active98 b98w b98wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active98 b98w b98wq b98w_scan).1
    (scan_valid_pairs rows active98 b98w b98wq b98w_scan).2
    (by decide +kernel)
end case98
namespace case99
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active99 i = true → Holds x i
private def b99w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,4320786984050425842),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(21,720131164008404307),(32,46)]
private def b99wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(4320786984050425842,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b99w_scan : scanOk active99 rows.toList 0 b99w b99wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active99 b99w b99wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active99 b99w b99wq b99w_scan).1
    (scan_valid_pairs rows active99 b99w b99wq b99w_scan).2
    (by decide +kernel)
end case99
namespace case100
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active100 i = true → Holds x i
private def b100w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,960174885344539076),(10,1440262328016808614),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(26,2880524656033617228),(32,46)]
private def b100wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(960174885344539076,AlphaZeroCrossRowTable.r8.form),(1440262328016808614,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(2880524656033617228,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b100w_scan : scanOk active100 rows.toList 0 b100w b100wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active100 b100w b100wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active100 b100w b100wq b100w_scan).1
    (scan_valid_pairs rows active100 b100w b100wq b100w_scan).2
    (by decide +kernel)
end case100
namespace case101
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active101 i = true → Holds x i
private def b101w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,960174885344539076),(10,1440262328016808614),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(26,2880524656033617228),(32,46)]
private def b101wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(960174885344539076,AlphaZeroCrossRowTable.r8.form),(1440262328016808614,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(2880524656033617228,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b101w_scan : scanOk active101 rows.toList 0 b101w b101wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active101 b101w b101wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active101 b101w b101wq b101w_scan).1
    (scan_valid_pairs rows active101 b101w b101wq b101w_scan).2
    (by decide +kernel)
end case101
namespace case102
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active102 i = true → Holds x i
private def b102w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,960174885344539076),(10,1440262328016808614),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(26,2880524656033617228),(32,46)]
private def b102wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(960174885344539076,AlphaZeroCrossRowTable.r8.form),(1440262328016808614,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(2880524656033617228,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b102w_scan : scanOk active102 rows.toList 0 b102w b102wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active102 b102w b102wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active102 b102w b102wq b102w_scan).1
    (scan_valid_pairs rows active102 b102w b102wq b102w_scan).2
    (by decide +kernel)
end case102
namespace case103
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active103 i = true → Holds x i
private def b103w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,960174885344539076),(10,1440262328016808614),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(26,2880524656033617228),(32,46)]
private def b103wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(960174885344539076,AlphaZeroCrossRowTable.r8.form),(1440262328016808614,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(2880524656033617228,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b103w_scan : scanOk active103 rows.toList 0 b103w b103wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active103 b103w b103wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active103 b103w b103wq b103w_scan).1
    (scan_valid_pairs rows active103 b103w b103wq b103w_scan).2
    (by decide +kernel)
end case103
namespace case104
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active104 i = true → Holds x i
private def b104w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,2880524656033617228),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(27,720131164008404307),(32,46)]
private def b104wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(2880524656033617228,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b104w_scan : scanOk active104 rows.toList 0 b104w b104wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active104 b104w b104wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active104 b104w b104wq b104w_scan).1
    (scan_valid_pairs rows active104 b104w b104wq b104w_scan).2
    (by decide +kernel)
end case104
namespace case105
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active105 i = true → Holds x i
private def b105w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,2880524656033617228),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(27,720131164008404307),(32,46)]
private def b105wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(2880524656033617228,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b105w_scan : scanOk active105 rows.toList 0 b105w b105wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active105 b105w b105wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active105 b105w b105wq b105w_scan).1
    (scan_valid_pairs rows active105 b105w b105wq b105w_scan).2
    (by decide +kernel)
end case105
namespace case106
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active106 i = true → Holds x i
private def b106w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,2880524656033617228),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(27,720131164008404307),(32,46)]
private def b106wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(2880524656033617228,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b106w_scan : scanOk active106 rows.toList 0 b106w b106wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active106 b106w b106wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active106 b106w b106wq b106w_scan).1
    (scan_valid_pairs rows active106 b106w b106wq b106w_scan).2
    (by decide +kernel)
end case106
namespace case107
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active107 i = true → Holds x i
private def b107w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,2880524656033617228),(11,4320786984050425842),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(20,1440262328016808614),(27,720131164008404307),(32,46)]
private def b107wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(2880524656033617228,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r20.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b107w_scan : scanOk active107 rows.toList 0 b107w b107wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active107 b107w b107wq 3818974362979620407218 x hx h (by decide)
    (scan_valid_pairs rows active107 b107w b107wq b107w_scan).1
    (scan_valid_pairs rows active107 b107w b107wq b107w_scan).2
    (by decide +kernel)
end case107
namespace case108
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active108 i = true → Holds x i
private def b108w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,2160393492025212921),(11,4320786984050425842),(12,720131164008404307),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(21,720131164008404307),(28,1440262328016808614),(32,46)]
private def b108wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(2160393492025212921,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(1440262328016808614,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b108w_scan : scanOk active108 rows.toList 0 b108w b108wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active108 b108w b108wq 3818254231815612002911 x hx h (by decide)
    (scan_valid_pairs rows active108 b108w b108wq b108w_scan).1
    (scan_valid_pairs rows active108 b108w b108wq b108w_scan).2
    (by decide +kernel)
end case108
namespace case109
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active109 i = true → Holds x i
private def b109w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(10,2160393492025212921),(11,4320786984050425842),(12,720131164008404307),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(21,720131164008404307),(28,1440262328016808614),(32,46)]
private def b109wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(2160393492025212921,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r21.form),(1440262328016808614,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b109w_scan : scanOk active109 rows.toList 0 b109w b109wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active109 b109w b109wq 3818254231815612002911 x hx h (by decide)
    (scan_valid_pairs rows active109 b109w b109wq b109w_scan).1
    (scan_valid_pairs rows active109 b109w b109wq b109w_scan).2
    (by decide +kernel)
end case109
namespace case110
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active110 i = true → Holds x i
private def b110w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,480087442672269538),(11,8641573968100851684),(12,1440262328016808614),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(23,1440262328016808614),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b110wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(480087442672269538,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(1440262328016808614,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r23.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b110w_scan : scanOk active110 rows.toList 0 b110w b110wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active110 b110w b110wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active110 b110w b110wq b110w_scan).1
    (scan_valid_pairs rows active110 b110w b110wq b110w_scan).2
    (by decide +kernel)
end case110
namespace case111
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active111 i = true → Holds x i
private def b111w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,1920349770689078152),(11,8641573968100851684),(12,720131164008404307),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(24,720131164008404307),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b111wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(1920349770689078152,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r24.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b111w_scan : scanOk active111 rows.toList 0 b111w b111wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active111 b111w b111wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active111 b111w b111wq b111w_scan).1
    (scan_valid_pairs rows active111 b111w b111wq b111w_scan).2
    (by decide +kernel)
end case111
namespace case112
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active112 i = true → Holds x i
private def b112w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,1920349770689078152),(11,9361705132109255991),(12,720131164008404307),(13,1440262328016808614),(14,5761049312067234456),(15,1440262328016808614),(17,1440262328016808614),(18,480087442672269538),(22,720131164008404307),(26,5761049312067234456),(28,2160393492025212921),(32,92)]
private def b112wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(1920349770689078152,AlphaZeroCrossRowTable.r8.form),(9361705132109255991,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(1440262328016808614,AlphaZeroCrossRowTable.r13.form),(5761049312067234456,AlphaZeroCrossRowTable.r14.form),(1440262328016808614,AlphaZeroCrossRowTable.r15.form),(1440262328016808614,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r22.form),(5761049312067234456,AlphaZeroCrossRowTable.r26.form),(2160393492025212921,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b112w_scan : scanOk active112 rows.toList 0 b112w b112wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active112 b112w b112wq 7636508463631224005822 x hx h (by decide)
    (scan_valid_pairs rows active112 b112w b112wq b112w_scan).1
    (scan_valid_pairs rows active112 b112w b112wq b112w_scan).2
    (by decide +kernel)
end case112
namespace case113
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active113 i = true → Holds x i
private def b113w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,1920349770689078152),(11,9361705132109255991),(12,720131164008404307),(13,1440262328016808614),(14,5761049312067234456),(15,1440262328016808614),(17,1440262328016808614),(18,480087442672269538),(22,720131164008404307),(26,5761049312067234456),(28,2160393492025212921),(32,92)]
private def b113wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(1920349770689078152,AlphaZeroCrossRowTable.r8.form),(9361705132109255991,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(1440262328016808614,AlphaZeroCrossRowTable.r13.form),(5761049312067234456,AlphaZeroCrossRowTable.r14.form),(1440262328016808614,AlphaZeroCrossRowTable.r15.form),(1440262328016808614,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r22.form),(5761049312067234456,AlphaZeroCrossRowTable.r26.form),(2160393492025212921,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b113w_scan : scanOk active113 rows.toList 0 b113w b113wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active113 b113w b113wq 7636508463631224005822 x hx h (by decide)
    (scan_valid_pairs rows active113 b113w b113wq b113w_scan).1
    (scan_valid_pairs rows active113 b113w b113wq b113w_scan).2
    (by decide +kernel)
end case113
namespace case114
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active114 i = true → Holds x i
private def b114w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,480087442672269538),(11,8641573968100851684),(12,1440262328016808614),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(23,1440262328016808614),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b114wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(480087442672269538,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(1440262328016808614,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r23.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b114w_scan : scanOk active114 rows.toList 0 b114w b114wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active114 b114w b114wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active114 b114w b114wq b114w_scan).1
    (scan_valid_pairs rows active114 b114w b114wq b114w_scan).2
    (by decide +kernel)
end case114
namespace case115
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active115 i = true → Holds x i
private def b115w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,1920349770689078152),(11,8641573968100851684),(12,720131164008404307),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(24,720131164008404307),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b115wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(1920349770689078152,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r24.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b115w_scan : scanOk active115 rows.toList 0 b115w b115wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active115 b115w b115wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active115 b115w b115wq b115w_scan).1
    (scan_valid_pairs rows active115 b115w b115wq b115w_scan).2
    (by decide +kernel)
end case115
namespace case116
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active116 i = true → Holds x i
private def b116w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,720131164008404307),(11,4320786984050425842),(12,720131164008404307),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(27,720131164008404307),(28,1440262328016808614),(32,46)]
private def b116wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(720131164008404307,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(1440262328016808614,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b116w_scan : scanOk active116 rows.toList 0 b116w b116wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active116 b116w b116wq 3818254231815612002911 x hx h (by decide)
    (scan_valid_pairs rows active116 b116w b116wq b116w_scan).1
    (scan_valid_pairs rows active116 b116w b116wq b116w_scan).2
    (by decide +kernel)
end case116
namespace case117
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active117 i = true → Holds x i
private def b117w : Weights := [(0,15795295088052328600),(1,695683077589053400),(2,6766105792692861520),(3,18850099272800),(5,-11042011181462199374),(6,14402623280168086140),(8,240043721336134769),(9,720131164008404307),(10,720131164008404307),(11,4320786984050425842),(12,720131164008404307),(13,720131164008404307),(14,2880524656033617228),(15,720131164008404307),(17,720131164008404307),(18,240043721336134769),(27,720131164008404307),(28,1440262328016808614),(32,46)]
private def b117wq : List (ℤ × Form) := [(15795295088052328600,AlphaZeroCrossRowTable.r0.form),(695683077589053400,AlphaZeroCrossRowTable.r1.form),(6766105792692861520,AlphaZeroCrossRowTable.r2.form),(18850099272800,AlphaZeroCrossRowTable.r3.form),(-11042011181462199374,AlphaZeroCrossRowTable.r5.form),(14402623280168086140,AlphaZeroCrossRowTable.r6.form),(240043721336134769,AlphaZeroCrossRowTable.r8.form),(720131164008404307,AlphaZeroCrossRowTable.r9.form),(720131164008404307,AlphaZeroCrossRowTable.r10.form),(4320786984050425842,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(720131164008404307,AlphaZeroCrossRowTable.r13.form),(2880524656033617228,AlphaZeroCrossRowTable.r14.form),(720131164008404307,AlphaZeroCrossRowTable.r15.form),(720131164008404307,AlphaZeroCrossRowTable.r17.form),(240043721336134769,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r27.form),(1440262328016808614,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b117w_scan : scanOk active117 rows.toList 0 b117w b117wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active117 b117w b117wq 3818254231815612002911 x hx h (by decide)
    (scan_valid_pairs rows active117 b117w b117wq b117w_scan).1
    (scan_valid_pairs rows active117 b117w b117wq b117w_scan).2
    (by decide +kernel)
end case117
namespace case118
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active118 i = true → Holds x i
private def b118w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,480087442672269538),(11,8641573968100851684),(12,1440262328016808614),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(23,1440262328016808614),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b118wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(480087442672269538,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(1440262328016808614,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(1440262328016808614,AlphaZeroCrossRowTable.r23.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b118w_scan : scanOk active118 rows.toList 0 b118w b118wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active118 b118w b118wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active118 b118w b118wq b118w_scan).1
    (scan_valid_pairs rows active118 b118w b118wq b118w_scan).2
    (by decide +kernel)
end case118
namespace case119
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active119 i = true → Holds x i
private def b119w : Weights := [(0,31590590176104657200),(1,1391366155178106800),(2,13532211585385723040),(3,37700198545600),(5,-22084022362924398748),(6,28805246560336172280),(8,1920349770689078152),(11,8641573968100851684),(12,720131164008404307),(13,5761049312067234456),(16,-2880524656033617228),(17,4320786984050425842),(18,480087442672269538),(24,720131164008404307),(25,720131164008404307),(28,5040918148058830149),(32,92)]
private def b119wq : List (ℤ × Form) := [(31590590176104657200,AlphaZeroCrossRowTable.r0.form),(1391366155178106800,AlphaZeroCrossRowTable.r1.form),(13532211585385723040,AlphaZeroCrossRowTable.r2.form),(37700198545600,AlphaZeroCrossRowTable.r3.form),(-22084022362924398748,AlphaZeroCrossRowTable.r5.form),(28805246560336172280,AlphaZeroCrossRowTable.r6.form),(1920349770689078152,AlphaZeroCrossRowTable.r8.form),(8641573968100851684,AlphaZeroCrossRowTable.r11.form),(720131164008404307,AlphaZeroCrossRowTable.r12.form),(5761049312067234456,AlphaZeroCrossRowTable.r13.form),(-2880524656033617228,AlphaZeroCrossRowTable.r16.form),(4320786984050425842,AlphaZeroCrossRowTable.r17.form),(480087442672269538,AlphaZeroCrossRowTable.r18.form),(720131164008404307,AlphaZeroCrossRowTable.r24.form),(720131164008404307,AlphaZeroCrossRowTable.r25.form),(5040918148058830149,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r32.form)]
private theorem b119w_scan : scanOk active119 rows.toList 0 b119w b119wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active119 b119w b119wq 7637948725959240814436 x hx h (by decide)
    (scan_valid_pairs rows active119 b119w b119wq b119w_scan).1
    (scan_valid_pairs rows active119 b119w b119wq b119w_scan).2
    (by decide +kernel)
end case119
namespace case120
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active120 i = true → Holds x i
private def b120w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,4320786687352851726),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(21,720131114558808621),(33,46)]
private def b120wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(4320786687352851726,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b120w_scan : scanOk active120 rows.toList 0 b120w b120wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active120 b120w b120wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active120 b120w b120wq b120w_scan).1
    (scan_valid_pairs rows active120 b120w b120wq b120w_scan).2
    (by decide +kernel)
end case120
namespace case121
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active121 i = true → Holds x i
private def b121w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,4320786687352851726),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(21,720131114558808621),(33,46)]
private def b121wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(4320786687352851726,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b121w_scan : scanOk active121 rows.toList 0 b121w b121wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active121 b121w b121wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active121 b121w b121wq b121w_scan).1
    (scan_valid_pairs rows active121 b121w b121wq b121w_scan).2
    (by decide +kernel)
end case121
namespace case122
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active122 i = true → Holds x i
private def b122w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,4320786687352851726),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(21,720131114558808621),(33,46)]
private def b122wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(4320786687352851726,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b122w_scan : scanOk active122 rows.toList 0 b122w b122wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active122 b122w b122wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active122 b122w b122wq b122w_scan).1
    (scan_valid_pairs rows active122 b122w b122wq b122w_scan).2
    (by decide +kernel)
end case122
namespace case123
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active123 i = true → Holds x i
private def b123w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,4320786687352851726),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(21,720131114558808621),(33,46)]
private def b123wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(4320786687352851726,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b123w_scan : scanOk active123 rows.toList 0 b123w b123wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active123 b123w b123wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active123 b123w b123wq b123w_scan).1
    (scan_valid_pairs rows active123 b123w b123wq b123w_scan).2
    (by decide +kernel)
end case123
namespace case124
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active124 i = true → Holds x i
private def b124w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,960174819411744828),(10,1440262229117617242),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(26,2880524458235234484),(33,46)]
private def b124wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(960174819411744828,AlphaZeroCrossRowTable.r8.form),(1440262229117617242,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(2880524458235234484,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b124w_scan : scanOk active124 rows.toList 0 b124w b124wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active124 b124w b124wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active124 b124w b124wq b124w_scan).1
    (scan_valid_pairs rows active124 b124w b124wq b124w_scan).2
    (by decide +kernel)
end case124
namespace case125
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active125 i = true → Holds x i
private def b125w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,960174819411744828),(10,1440262229117617242),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(26,2880524458235234484),(33,46)]
private def b125wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(960174819411744828,AlphaZeroCrossRowTable.r8.form),(1440262229117617242,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(2880524458235234484,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b125w_scan : scanOk active125 rows.toList 0 b125w b125wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active125 b125w b125wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active125 b125w b125wq b125w_scan).1
    (scan_valid_pairs rows active125 b125w b125wq b125w_scan).2
    (by decide +kernel)
end case125
namespace case126
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active126 i = true → Holds x i
private def b126w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,960174819411744828),(10,1440262229117617242),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(26,2880524458235234484),(33,46)]
private def b126wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(960174819411744828,AlphaZeroCrossRowTable.r8.form),(1440262229117617242,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(2880524458235234484,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b126w_scan : scanOk active126 rows.toList 0 b126w b126wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active126 b126w b126wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active126 b126w b126wq b126w_scan).1
    (scan_valid_pairs rows active126 b126w b126wq b126w_scan).2
    (by decide +kernel)
end case126
namespace case127
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active127 i = true → Holds x i
private def b127w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,960174819411744828),(10,1440262229117617242),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(26,2880524458235234484),(33,46)]
private def b127wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(960174819411744828,AlphaZeroCrossRowTable.r8.form),(1440262229117617242,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(2880524458235234484,AlphaZeroCrossRowTable.r26.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b127w_scan : scanOk active127 rows.toList 0 b127w b127wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active127 b127w b127wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active127 b127w b127wq b127w_scan).1
    (scan_valid_pairs rows active127 b127w b127wq b127w_scan).2
    (by decide +kernel)
end case127
namespace case128
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active128 i = true → Holds x i
private def b128w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,2880524458235234484),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(27,720131114558808621),(33,46)]
private def b128wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(2880524458235234484,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b128w_scan : scanOk active128 rows.toList 0 b128w b128wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active128 b128w b128wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active128 b128w b128wq b128w_scan).1
    (scan_valid_pairs rows active128 b128w b128wq b128w_scan).2
    (by decide +kernel)
end case128
namespace case129
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active129 i = true → Holds x i
private def b129w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,2880524458235234484),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(27,720131114558808621),(33,46)]
private def b129wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(2880524458235234484,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b129w_scan : scanOk active129 rows.toList 0 b129w b129wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active129 b129w b129wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active129 b129w b129wq b129w_scan).1
    (scan_valid_pairs rows active129 b129w b129wq b129w_scan).2
    (by decide +kernel)
end case129
namespace case130
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active130 i = true → Holds x i
private def b130w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,2880524458235234484),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(27,720131114558808621),(33,46)]
private def b130wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(2880524458235234484,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b130w_scan : scanOk active130 rows.toList 0 b130w b130wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active130 b130w b130wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active130 b130w b130wq b130w_scan).1
    (scan_valid_pairs rows active130 b130w b130wq b130w_scan).2
    (by decide +kernel)
end case130
namespace case131
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active131 i = true → Holds x i
private def b131w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,2880524458235234484),(11,4320786687352851726),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(20,1440262229117617242),(27,720131114558808621),(33,46)]
private def b131wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(2880524458235234484,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r20.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b131w_scan : scanOk active131 rows.toList 0 b131w b131wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active131 b131w b131wq 4086111380903092235518 x hx h (by decide)
    (scan_valid_pairs rows active131 b131w b131wq b131w_scan).1
    (scan_valid_pairs rows active131 b131w b131wq b131w_scan).2
    (by decide +kernel)
end case131
namespace case132
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active132 i = true → Holds x i
private def b132w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,2160393343676425863),(11,4320786687352851726),(12,720131114558808621),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(21,720131114558808621),(28,1440262229117617242),(33,46)]
private def b132wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(2160393343676425863,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(1440262229117617242,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b132w_scan : scanOk active132 rows.toList 0 b132w b132wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active132 b132w b132wq 4085391249788533426897 x hx h (by decide)
    (scan_valid_pairs rows active132 b132w b132wq b132w_scan).1
    (scan_valid_pairs rows active132 b132w b132wq b132w_scan).2
    (by decide +kernel)
end case132
namespace case133
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active133 i = true → Holds x i
private def b133w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(10,2160393343676425863),(11,4320786687352851726),(12,720131114558808621),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(21,720131114558808621),(28,1440262229117617242),(33,46)]
private def b133wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(2160393343676425863,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r21.form),(1440262229117617242,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b133w_scan : scanOk active133 rows.toList 0 b133w b133wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active133 b133w b133wq 4085391249788533426897 x hx h (by decide)
    (scan_valid_pairs rows active133 b133w b133wq b133w_scan).1
    (scan_valid_pairs rows active133 b133w b133wq b133w_scan).2
    (by decide +kernel)
end case133
namespace case134
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active134 i = true → Holds x i
private def b134w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,480087409705872414),(11,8641573374705703452),(12,1440262229117617242),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(23,1440262229117617242),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b134wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(480087409705872414,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(1440262229117617242,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r23.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b134w_scan : scanOk active134 rows.toList 0 b134w b134wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active134 b134w b134wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active134 b134w b134wq b134w_scan).1
    (scan_valid_pairs rows active134 b134w b134wq b134w_scan).2
    (by decide +kernel)
end case134
namespace case135
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active135 i = true → Holds x i
private def b135w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,1920349638823489656),(11,8641573374705703452),(12,720131114558808621),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(24,720131114558808621),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b135wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(1920349638823489656,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r24.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b135w_scan : scanOk active135 rows.toList 0 b135w b135wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active135 b135w b135wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active135 b135w b135wq b135w_scan).1
    (scan_valid_pairs rows active135 b135w b135wq b135w_scan).2
    (by decide +kernel)
end case135
namespace case136
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active136 i = true → Holds x i
private def b136w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,1920349638823489656),(11,9361704489264512073),(12,720131114558808621),(13,1440262229117617242),(14,5761048916470468968),(15,1440262229117617242),(17,1440262229117617242),(18,480087409705872414),(22,720131114558808621),(26,5761048916470468968),(28,2160393343676425863),(33,92)]
private def b136wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(1920349638823489656,AlphaZeroCrossRowTable.r8.form),(9361704489264512073,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(1440262229117617242,AlphaZeroCrossRowTable.r13.form),(5761048916470468968,AlphaZeroCrossRowTable.r14.form),(1440262229117617242,AlphaZeroCrossRowTable.r15.form),(1440262229117617242,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r22.form),(5761048916470468968,AlphaZeroCrossRowTable.r26.form),(2160393343676425863,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b136w_scan : scanOk active136 rows.toList 0 b136w b136wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active136 b136w b136wq 8170782499577066853794 x hx h (by decide)
    (scan_valid_pairs rows active136 b136w b136wq b136w_scan).1
    (scan_valid_pairs rows active136 b136w b136wq b136w_scan).2
    (by decide +kernel)
end case136
namespace case137
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active137 i = true → Holds x i
private def b137w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,1920349638823489656),(11,9361704489264512073),(12,720131114558808621),(13,1440262229117617242),(14,5761048916470468968),(15,1440262229117617242),(17,1440262229117617242),(18,480087409705872414),(22,720131114558808621),(26,5761048916470468968),(28,2160393343676425863),(33,92)]
private def b137wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(1920349638823489656,AlphaZeroCrossRowTable.r8.form),(9361704489264512073,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(1440262229117617242,AlphaZeroCrossRowTable.r13.form),(5761048916470468968,AlphaZeroCrossRowTable.r14.form),(1440262229117617242,AlphaZeroCrossRowTable.r15.form),(1440262229117617242,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r22.form),(5761048916470468968,AlphaZeroCrossRowTable.r26.form),(2160393343676425863,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b137w_scan : scanOk active137 rows.toList 0 b137w b137wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active137 b137w b137wq 8170782499577066853794 x hx h (by decide)
    (scan_valid_pairs rows active137 b137w b137wq b137w_scan).1
    (scan_valid_pairs rows active137 b137w b137wq b137w_scan).2
    (by decide +kernel)
end case137
namespace case138
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active138 i = true → Holds x i
private def b138w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,480087409705872414),(11,8641573374705703452),(12,1440262229117617242),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(23,1440262229117617242),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b138wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(480087409705872414,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(1440262229117617242,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r23.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b138w_scan : scanOk active138 rows.toList 0 b138w b138wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active138 b138w b138wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active138 b138w b138wq b138w_scan).1
    (scan_valid_pairs rows active138 b138w b138wq b138w_scan).2
    (by decide +kernel)
end case138
namespace case139
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active139 i = true → Holds x i
private def b139w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,1920349638823489656),(11,8641573374705703452),(12,720131114558808621),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(24,720131114558808621),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b139wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(1920349638823489656,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r24.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b139w_scan : scanOk active139 rows.toList 0 b139w b139wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active139 b139w b139wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active139 b139w b139wq b139w_scan).1
    (scan_valid_pairs rows active139 b139w b139wq b139w_scan).2
    (by decide +kernel)
end case139
namespace case140
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active140 i = true → Holds x i
private def b140w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,720131114558808621),(11,4320786687352851726),(12,720131114558808621),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(27,720131114558808621),(28,1440262229117617242),(33,46)]
private def b140wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(720131114558808621,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(1440262229117617242,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b140w_scan : scanOk active140 rows.toList 0 b140w b140wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active140 b140w b140wq 4085391249788533426897 x hx h (by decide)
    (scan_valid_pairs rows active140 b140w b140wq b140w_scan).1
    (scan_valid_pairs rows active140 b140w b140wq b140w_scan).2
    (by decide +kernel)
end case140
namespace case141
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active141 i = true → Holds x i
private def b141w : Weights := [(0,15795315860303580968),(1,695704886689064168),(2,6767340612840847760),(3,40706965177600),(5,-11042010423235065522),(6,14402622291176172420),(8,240043704852936207),(9,720131114558808621),(10,720131114558808621),(11,4320786687352851726),(12,720131114558808621),(13,720131114558808621),(14,2880524458235234484),(15,720131114558808621),(17,720131114558808621),(18,240043704852936207),(27,720131114558808621),(28,1440262229117617242),(33,46)]
private def b141wq : List (ℤ × Form) := [(15795315860303580968,AlphaZeroCrossRowTable.r0.form),(695704886689064168,AlphaZeroCrossRowTable.r1.form),(6767340612840847760,AlphaZeroCrossRowTable.r2.form),(40706965177600,AlphaZeroCrossRowTable.r3.form),(-11042010423235065522,AlphaZeroCrossRowTable.r5.form),(14402622291176172420,AlphaZeroCrossRowTable.r6.form),(240043704852936207,AlphaZeroCrossRowTable.r8.form),(720131114558808621,AlphaZeroCrossRowTable.r9.form),(720131114558808621,AlphaZeroCrossRowTable.r10.form),(4320786687352851726,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(720131114558808621,AlphaZeroCrossRowTable.r13.form),(2880524458235234484,AlphaZeroCrossRowTable.r14.form),(720131114558808621,AlphaZeroCrossRowTable.r15.form),(720131114558808621,AlphaZeroCrossRowTable.r17.form),(240043704852936207,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r27.form),(1440262229117617242,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b141w_scan : scanOk active141 rows.toList 0 b141w b141wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active141 b141w b141wq 4085391249788533426897 x hx h (by decide)
    (scan_valid_pairs rows active141 b141w b141wq b141w_scan).1
    (scan_valid_pairs rows active141 b141w b141wq b141w_scan).2
    (by decide +kernel)
end case141
namespace case142
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active142 i = true → Holds x i
private def b142w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,480087409705872414),(11,8641573374705703452),(12,1440262229117617242),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(23,1440262229117617242),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b142wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(480087409705872414,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(1440262229117617242,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(1440262229117617242,AlphaZeroCrossRowTable.r23.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b142w_scan : scanOk active142 rows.toList 0 b142w b142wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active142 b142w b142wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active142 b142w b142wq b142w_scan).1
    (scan_valid_pairs rows active142 b142w b142wq b142w_scan).2
    (by decide +kernel)
end case142
namespace case143
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active143 i = true → Holds x i
private def b143w : Weights := [(0,31590631720607161936),(1,1391409773378128336),(2,13534681225681695520),(3,81413930355200),(5,-22084020846470131044),(6,28805244582352344840),(8,1920349638823489656),(11,8641573374705703452),(12,720131114558808621),(13,5761048916470468968),(16,-2880524458235234484),(17,4320786687352851726),(18,480087409705872414),(24,720131114558808621),(25,720131114558808621),(28,5040917801911660347),(33,92)]
private def b143wq : List (ℤ × Form) := [(31590631720607161936,AlphaZeroCrossRowTable.r0.form),(1391409773378128336,AlphaZeroCrossRowTable.r1.form),(13534681225681695520,AlphaZeroCrossRowTable.r2.form),(81413930355200,AlphaZeroCrossRowTable.r3.form),(-22084020846470131044,AlphaZeroCrossRowTable.r5.form),(28805244582352344840,AlphaZeroCrossRowTable.r6.form),(1920349638823489656,AlphaZeroCrossRowTable.r8.form),(8641573374705703452,AlphaZeroCrossRowTable.r11.form),(720131114558808621,AlphaZeroCrossRowTable.r12.form),(5761048916470468968,AlphaZeroCrossRowTable.r13.form),(-2880524458235234484,AlphaZeroCrossRowTable.r16.form),(4320786687352851726,AlphaZeroCrossRowTable.r17.form),(480087409705872414,AlphaZeroCrossRowTable.r18.form),(720131114558808621,AlphaZeroCrossRowTable.r24.form),(720131114558808621,AlphaZeroCrossRowTable.r25.form),(5040917801911660347,AlphaZeroCrossRowTable.r28.form),(92,AlphaZeroCrossRowTable.r33.form)]
private theorem b143w_scan : scanOk active143 rows.toList 0 b143w b143wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active143 b143w b143wq 8172222761806184471036 x hx h (by decide)
    (scan_valid_pairs rows active143 b143w b143wq b143w_scan).1
    (scan_valid_pairs rows active143 b143w b143wq b143w_scan).2
    (by decide +kernel)
end case143
end alphaZeroCross
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAlphaZeroCross

-- merged module BetaKernelAlphaZeroCrossRows
section Merged_BetaKernelAlphaZeroCrossRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaZeroCross
open AlphaZeroCrossRowTable
set_option maxHeartbeats 750000
set_option maxRecDepth 2500
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.alphaZeroCross.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.alphaZeroCross.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.alphaZeroCross.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.alphaZeroCross.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]
def Predicate4 (x : ℕ → ℚ) : Prop := (((-(44620 : ℚ)) + ((3 : ℚ) * (x 6)) + ((1 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.alphaZeroCross.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.alphaZeroCross.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.alphaZeroCross.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]
def Predicate7 (x : ℕ → ℚ) : Prop := (((-(433453 : ℚ)) + ((1 : ℚ) * (x 1)) + ((2 : ℚ) * (x 3))) < (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.alphaZeroCross.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.alphaZeroCross.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.alphaZeroCross.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.alphaZeroCross.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.alphaZeroCross.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.alphaZeroCross.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.alphaZeroCross.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.alphaZeroCross.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.alphaZeroCross.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 20) = ((x 18) + ((2 : ℚ) * (x 16))))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.alphaZeroCross.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]
def Predicate17 (x : ℕ → ℚ) : Prop := ((((524288 : ℚ) + (x 15) + (x 16)) - ((x 11) / (2 : ℚ))) ≤ (x 22))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.alphaZeroCross.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]
def Predicate18 (x : ℕ → ℚ) : Prop := ((((3 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((18 : ℚ) * (x 22))) ≤ (((18 : ℚ) * (x 10)) + ((4 : ℚ) * (x 8)) + ((6 : ℚ) * (x 18)) + ((60 : ℚ) * (x 3)) + ((-72 : ℚ) * (x 6))))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.alphaZeroCross.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]
def Predicate19 (x : ℕ → ℚ) : Prop := (((179266549 : ℚ) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.alphaZeroCross.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.alphaZeroCross.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.alphaZeroCross.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.alphaZeroCross.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]
def Predicate23 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.alphaZeroCross.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]
def Predicate24 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.alphaZeroCross.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.alphaZeroCross.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]
def Predicate26 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.alphaZeroCross.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]
def Predicate27 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.alphaZeroCross.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]
def Predicate28 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.alphaZeroCross.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]
def Predicate29 (x : ℕ → ℚ) : Prop := (((184509424 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(400 : ℚ)) * (x 4)) + ((-(400 : ℚ)) * (x 5)) + ((8000 : ℚ) * (x 6)) + ((-(400 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaZeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(662049278740993773156692 : ℚ)) + ((120021860708075148 : ℚ) * (x 2)) + ((328238243242244196 : ℚ) * (x 4)) + ((164112025682499396 : ℚ) * (x 5)) + ((-(114315675511027596 : ℚ)) * (x 6)) + ((204892383400 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaZeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := (((-(662046329613646343741580 : ℚ)) + ((120021852466475867 : ℚ) * (x 2)) + ((328238458277671790 : ℚ) * (x 4)) + ((164112251988022190 : ℚ) * (x 5)) + ((-(114302240653002784 : ℚ)) * (x 6)) + ((442467012800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaZeroCross.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]
def Predicate32 (x : ℕ → ℚ) : Prop := (((-(1324098557040618739821780 : ℚ)) + ((240043721336134769 : ℚ) * (x 2)) + ((656476486265661190 : ℚ) * (x 4)) + ((328224051255589990 : ℚ) * (x 5)) + ((-(228631350945844388 : ℚ)) * (x 6)) + ((409784766800 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.alphaZeroCross.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]
def Predicate33 (x : ℕ → ℚ) : Prop := (((-(1324092658785923880991556 : ℚ)) + ((240043704852936207 : ℚ) * (x 2)) + ((656476916336516378 : ℚ) * (x 4)) + ((328224503866635578 : ℚ) * (x 5)) + ((-(228604481229794764 : ℚ)) * (x 6)) + ((884934025600 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.alphaZeroCross.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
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
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate29 x ∨ Predicate30 x ∨ Predicate31 x ∨ Predicate32 x ∨ Predicate33 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate28 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate26 x ∨ Predicate27 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate25 x
def SecondPlaneUpper (x : ℕ → ℚ) : Prop := Predicate23 x ∨ Predicate24 x
private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case0.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case1.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case2.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case3.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case4.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case5.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case6.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case7.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case8.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case9.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case10.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case11.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case12.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case13.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case14.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case15.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case16.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case17.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case18.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case19.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case20.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case21.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case22.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate19 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case23.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate19 x hx p
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
private theorem exclude_case24 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case24.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active24,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate29 x hx p
private theorem exclude_case25 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case25.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active25,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate29 x hx p
private theorem exclude_case26 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case26.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active26,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate29 x hx p
private theorem exclude_case27 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case27.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active27,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate29 x hx p
private theorem exclude_case28 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case28.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active28,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate29 x hx p
private theorem exclude_case29 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case29.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active29,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate29 x hx p
private theorem exclude_case30 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case30.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active30,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate29 x hx p
private theorem exclude_case31 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case31.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active31,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate29 x hx p
private theorem exclude_case32 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case32.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active32,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate29 x hx p
private theorem exclude_case33 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case33.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active33,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate29 x hx p
private theorem exclude_case34 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case34.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active34,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate29 x hx p
private theorem exclude_case35 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case35.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active35,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate29 x hx p
private theorem exclude_case36 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case36.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active36,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case37 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case37.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active37,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case38 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case38.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active38,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case39 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case39.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active39,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case40 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case40.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active40,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case41 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case41.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active41,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case42 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case42.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active42,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case43 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case43.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active43,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case44 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case44.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active44,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case45 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case45.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active45,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case46 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case46.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active46,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case47 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate29 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case47.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active47,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate29 x hx p
private theorem exclude_case48 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case48.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active48,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate30 x hx p
private theorem exclude_case49 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case49.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active49,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate30 x hx p
private theorem exclude_case50 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case50.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active50,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate30 x hx p
private theorem exclude_case51 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case51.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active51,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate30 x hx p
private theorem exclude_case52 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case52.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active52,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate30 x hx p
private theorem exclude_case53 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case53.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active53,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate30 x hx p
private theorem exclude_case54 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case54.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active54,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate30 x hx p
private theorem exclude_case55 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case55.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active55,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate30 x hx p
private theorem exclude_case56 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case56.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active56,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate30 x hx p
private theorem exclude_case57 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case57.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active57,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate30 x hx p
private theorem exclude_case58 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case58.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active58,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate30 x hx p
private theorem exclude_case59 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case59.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active59,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate30 x hx p
private theorem exclude_case60 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case60.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active60,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case61 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case61.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active61,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case62 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case62.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active62,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case63 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case63.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active63,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case64 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case64.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active64,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case65 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case65.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active65,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case66 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case66.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active66,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case67 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case67.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active67,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case68 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case68.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active68,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case69 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case69.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active69,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case70 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case70.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active70,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case71 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate30 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case71.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active71,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate30 x hx p
private theorem exclude_case72 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case72.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active72,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate31 x hx p
private theorem exclude_case73 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case73.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active73,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate31 x hx p
private theorem exclude_case74 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case74.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active74,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate31 x hx p
private theorem exclude_case75 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case75.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active75,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate31 x hx p
private theorem exclude_case76 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case76.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active76,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate31 x hx p
private theorem exclude_case77 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case77.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active77,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate31 x hx p
private theorem exclude_case78 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case78.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active78,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate31 x hx p
private theorem exclude_case79 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case79.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active79,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate31 x hx p
private theorem exclude_case80 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case80.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active80,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate31 x hx p
private theorem exclude_case81 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case81.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active81,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate31 x hx p
private theorem exclude_case82 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case82.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active82,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate31 x hx p
private theorem exclude_case83 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case83.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active83,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate31 x hx p
private theorem exclude_case84 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case84.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active84,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case85 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case85.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active85,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case86 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case86.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active86,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case87 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case87.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active87,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case88 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case88.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active88,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case89 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case89.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active89,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case90 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case90.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active90,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case91 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case91.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active91,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case92 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case92.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active92,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case93 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case93.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active93,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case94 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case94.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active94,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case95 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate31 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case95.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active95,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate31 x hx p
private theorem exclude_case96 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case96.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active96,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate32 x hx p
private theorem exclude_case97 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case97.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active97,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate32 x hx p
private theorem exclude_case98 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case98.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active98,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate32 x hx p
private theorem exclude_case99 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case99.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active99,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate32 x hx p
private theorem exclude_case100 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case100.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active100,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate32 x hx p
private theorem exclude_case101 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case101.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active101,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate32 x hx p
private theorem exclude_case102 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case102.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active102,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate32 x hx p
private theorem exclude_case103 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case103.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active103,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate32 x hx p
private theorem exclude_case104 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case104.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active104,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate32 x hx p
private theorem exclude_case105 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case105.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active105,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate32 x hx p
private theorem exclude_case106 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case106.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active106,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate32 x hx p
private theorem exclude_case107 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case107.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active107,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate32 x hx p
private theorem exclude_case108 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case108.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active108,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case109 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case109.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active109,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case110 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case110.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active110,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case111 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case111.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active111,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case112 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case112.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active112,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case113 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case113.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active113,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case114 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case114.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active114,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case115 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case115.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active115,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case116 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case116.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active116,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case117 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case117.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active117,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case118 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case118.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active118,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case119 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate32 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case119.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active119,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate32 x hx p
private theorem exclude_case120 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case120.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active120,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate33 x hx p
private theorem exclude_case121 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case121.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active121,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate33 x hx p
private theorem exclude_case122 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case122.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active122,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate33 x hx p
private theorem exclude_case123 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case123.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active123,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate33 x hx p
private theorem exclude_case124 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case124.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active124,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate33 x hx p
private theorem exclude_case125 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case125.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active125,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate33 x hx p
private theorem exclude_case126 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case126.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active126,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate33 x hx p
private theorem exclude_case127 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case127.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active127,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate33 x hx p
private theorem exclude_case128 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case128.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active128,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate33 x hx p
private theorem exclude_case129 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case129.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active129,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate33 x hx p
private theorem exclude_case130 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case130.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active130,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate33 x hx p
private theorem exclude_case131 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate20 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case131.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active131,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate20 x hx h
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate33 x hx p
private theorem exclude_case132 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case132.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active132,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case133 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case133.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active133,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case134 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case134.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active134,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case135 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate21 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case135.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active135,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate21 x hx u
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case136 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case136.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active136,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case137 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case137.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active137,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case138 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case138.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active138,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case139 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate26 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case139.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active139,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate26 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case140 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case140.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active140,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate23 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case141 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate22 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case141.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active141,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate22 x hx v
  · exact predicate24 x hx w
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case142 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate23 x) : False := by
  apply BetaKernel.alphaZeroCross.case142.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active142,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate23 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
private theorem exclude_case143 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i)
    (p : Predicate33 x) (h : Predicate28 x) (u : Predicate27 x) (v : Predicate25 x) (w : Predicate24 x) : False := by
  apply BetaKernel.alphaZeroCross.case143.infeasible x hx
  intro i active
  simp [BetaKernel.alphaZeroCross.active143,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate24 x hx w
  · exact predicate25 x hx v
  · exact predicate27 x hx u
  · exact predicate28 x hx h
  · exact predicate33 x hx p
theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : PolarUpper x) (rows4 : SecondPlaneUpper x) : False := by
  have rows : ∀ i, i<19 → BetaKernel.alphaZeroCross.Holds x i := by
    suffices proof : ∀ i : Fin 19, BetaKernel.alphaZeroCross.Holds x i.val by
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
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w
  · exact exclude_case0 x hx rows p h u v w
  · exact exclude_case1 x hx rows p h u v w
  · exact exclude_case2 x hx rows p h u v w
  · exact exclude_case3 x hx rows p h u v w
  · exact exclude_case4 x hx rows p h u v w
  · exact exclude_case5 x hx rows p h u v w
  · exact exclude_case6 x hx rows p h u v w
  · exact exclude_case7 x hx rows p h u v w
  · exact exclude_case8 x hx rows p h u v w
  · exact exclude_case9 x hx rows p h u v w
  · exact exclude_case10 x hx rows p h u v w
  · exact exclude_case11 x hx rows p h u v w
  · exact exclude_case12 x hx rows p h u v w
  · exact exclude_case13 x hx rows p h u v w
  · exact exclude_case14 x hx rows p h u v w
  · exact exclude_case15 x hx rows p h u v w
  · exact exclude_case16 x hx rows p h u v w
  · exact exclude_case17 x hx rows p h u v w
  · exact exclude_case18 x hx rows p h u v w
  · exact exclude_case19 x hx rows p h u v w
  · exact exclude_case20 x hx rows p h u v w
  · exact exclude_case21 x hx rows p h u v w
  · exact exclude_case22 x hx rows p h u v w
  · exact exclude_case23 x hx rows p h u v w
  · exact exclude_case24 x hx rows p h u v w
  · exact exclude_case25 x hx rows p h u v w
  · exact exclude_case26 x hx rows p h u v w
  · exact exclude_case27 x hx rows p h u v w
  · exact exclude_case28 x hx rows p h u v w
  · exact exclude_case29 x hx rows p h u v w
  · exact exclude_case30 x hx rows p h u v w
  · exact exclude_case31 x hx rows p h u v w
  · exact exclude_case32 x hx rows p h u v w
  · exact exclude_case33 x hx rows p h u v w
  · exact exclude_case34 x hx rows p h u v w
  · exact exclude_case35 x hx rows p h u v w
  · exact exclude_case36 x hx rows p h u v w
  · exact exclude_case37 x hx rows p h u v w
  · exact exclude_case38 x hx rows p h u v w
  · exact exclude_case39 x hx rows p h u v w
  · exact exclude_case40 x hx rows p h u v w
  · exact exclude_case41 x hx rows p h u v w
  · exact exclude_case42 x hx rows p h u v w
  · exact exclude_case43 x hx rows p h u v w
  · exact exclude_case44 x hx rows p h u v w
  · exact exclude_case45 x hx rows p h u v w
  · exact exclude_case46 x hx rows p h u v w
  · exact exclude_case47 x hx rows p h u v w
  · exact exclude_case48 x hx rows p h u v w
  · exact exclude_case49 x hx rows p h u v w
  · exact exclude_case50 x hx rows p h u v w
  · exact exclude_case51 x hx rows p h u v w
  · exact exclude_case52 x hx rows p h u v w
  · exact exclude_case53 x hx rows p h u v w
  · exact exclude_case54 x hx rows p h u v w
  · exact exclude_case55 x hx rows p h u v w
  · exact exclude_case56 x hx rows p h u v w
  · exact exclude_case57 x hx rows p h u v w
  · exact exclude_case58 x hx rows p h u v w
  · exact exclude_case59 x hx rows p h u v w
  · exact exclude_case60 x hx rows p h u v w
  · exact exclude_case61 x hx rows p h u v w
  · exact exclude_case62 x hx rows p h u v w
  · exact exclude_case63 x hx rows p h u v w
  · exact exclude_case64 x hx rows p h u v w
  · exact exclude_case65 x hx rows p h u v w
  · exact exclude_case66 x hx rows p h u v w
  · exact exclude_case67 x hx rows p h u v w
  · exact exclude_case68 x hx rows p h u v w
  · exact exclude_case69 x hx rows p h u v w
  · exact exclude_case70 x hx rows p h u v w
  · exact exclude_case71 x hx rows p h u v w
  · exact exclude_case72 x hx rows p h u v w
  · exact exclude_case73 x hx rows p h u v w
  · exact exclude_case74 x hx rows p h u v w
  · exact exclude_case75 x hx rows p h u v w
  · exact exclude_case76 x hx rows p h u v w
  · exact exclude_case77 x hx rows p h u v w
  · exact exclude_case78 x hx rows p h u v w
  · exact exclude_case79 x hx rows p h u v w
  · exact exclude_case80 x hx rows p h u v w
  · exact exclude_case81 x hx rows p h u v w
  · exact exclude_case82 x hx rows p h u v w
  · exact exclude_case83 x hx rows p h u v w
  · exact exclude_case84 x hx rows p h u v w
  · exact exclude_case85 x hx rows p h u v w
  · exact exclude_case86 x hx rows p h u v w
  · exact exclude_case87 x hx rows p h u v w
  · exact exclude_case88 x hx rows p h u v w
  · exact exclude_case89 x hx rows p h u v w
  · exact exclude_case90 x hx rows p h u v w
  · exact exclude_case91 x hx rows p h u v w
  · exact exclude_case92 x hx rows p h u v w
  · exact exclude_case93 x hx rows p h u v w
  · exact exclude_case94 x hx rows p h u v w
  · exact exclude_case95 x hx rows p h u v w
  · exact exclude_case96 x hx rows p h u v w
  · exact exclude_case97 x hx rows p h u v w
  · exact exclude_case98 x hx rows p h u v w
  · exact exclude_case99 x hx rows p h u v w
  · exact exclude_case100 x hx rows p h u v w
  · exact exclude_case101 x hx rows p h u v w
  · exact exclude_case102 x hx rows p h u v w
  · exact exclude_case103 x hx rows p h u v w
  · exact exclude_case104 x hx rows p h u v w
  · exact exclude_case105 x hx rows p h u v w
  · exact exclude_case106 x hx rows p h u v w
  · exact exclude_case107 x hx rows p h u v w
  · exact exclude_case108 x hx rows p h u v w
  · exact exclude_case109 x hx rows p h u v w
  · exact exclude_case110 x hx rows p h u v w
  · exact exclude_case111 x hx rows p h u v w
  · exact exclude_case112 x hx rows p h u v w
  · exact exclude_case113 x hx rows p h u v w
  · exact exclude_case114 x hx rows p h u v w
  · exact exclude_case115 x hx rows p h u v w
  · exact exclude_case116 x hx rows p h u v w
  · exact exclude_case117 x hx rows p h u v w
  · exact exclude_case118 x hx rows p h u v w
  · exact exclude_case119 x hx rows p h u v w
  · exact exclude_case120 x hx rows p h u v w
  · exact exclude_case121 x hx rows p h u v w
  · exact exclude_case122 x hx rows p h u v w
  · exact exclude_case123 x hx rows p h u v w
  · exact exclude_case124 x hx rows p h u v w
  · exact exclude_case125 x hx rows p h u v w
  · exact exclude_case126 x hx rows p h u v w
  · exact exclude_case127 x hx rows p h u v w
  · exact exclude_case128 x hx rows p h u v w
  · exact exclude_case129 x hx rows p h u v w
  · exact exclude_case130 x hx rows p h u v w
  · exact exclude_case131 x hx rows p h u v w
  · exact exclude_case132 x hx rows p h u v w
  · exact exclude_case133 x hx rows p h u v w
  · exact exclude_case134 x hx rows p h u v w
  · exact exclude_case135 x hx rows p h u v w
  · exact exclude_case136 x hx rows p h u v w
  · exact exclude_case137 x hx rows p h u v w
  · exact exclude_case138 x hx rows p h u v w
  · exact exclude_case139 x hx rows p h u v w
  · exact exclude_case140 x hx rows p h u v w
  · exact exclude_case141 x hx rows p h u v w
  · exact exclude_case142 x hx rows p h u v w
  · exact exclude_case143 x hx rows p h u v w
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaZeroCross

end Merged_BetaKernelAlphaZeroCrossRows
