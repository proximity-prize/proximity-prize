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
def r4 : Row := ⟨(n (-29999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
def r5 : Row := ⟨(n (-5242874) (n (-1) z z) (n 1 z z)), .eq⟩
def r6 : Row := ⟨(n 0 (n 0 (n 1 z z) (n (-1) z z)) (n 0 (n (-1) z z) z)), .eq⟩
def r7 : Row := ⟨(n (-433774) (n 1 (n 2 z z) z) z), .lt⟩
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
def r19 : Row := ⟨(n 356161991 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n 0 (n (-214) z z) (n 938 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r23 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) (n 0 (n 2 z z) z)) (n 0 z (n 2 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 (n 4 z z) z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r26 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r27 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r28 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r29 : Row := ⟨(n 361404866 (n 0 (n 0 (n (-214) z z) z) (n (-214) z z)) (n (-1) (n (-214) z z) (n 938 z z))), .lt⟩
def r30 : Row := ⟨(n (-978644384432373122594) (n 0 (n 0 (n 3114141268 z z) z) (n 243873668698644 z z)) (n 177531383717975 (n 487866514646810 z z) (n (-167009307299242) z z))), .le⟩
def r31 : Row := ⟨(n (-244658530062681084636) (n 0 (n 0 (n 1614543223 z z) z) (n 60969174331867 z z)) (n 44382788527583 (n 121967306928667 z z) (n (-41737228304258) z z))), .le⟩
def r32 : Row := ⟨(n (-1957288756333226740818) (n 0 (n 0 (n 6228282536 z z) z) (n 487747334274488 z z)) (n 355062765162607 (n 975733023046454 z z) (n (-334018612459906) z z))), .le⟩
def r33 : Row := ⟨(n (-1957268227969929172718) (n 0 (n 0 (n 12916345784 z z) z) (n 487753391532136 z z)) (n 355062305947321 (n 975738449182170 z z) (n (-333897824295486) z z))), .le⟩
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
def mw0 : ℤ := 32984
def mw1 : ℤ := 3424
def mw2 : ℤ := -3424
def mw3 : ℤ := 1926
def mw4 : ℤ := 1284
def mw5 : ℤ := 16456
def mw6 : ℤ := -1712
def mw7 : ℤ := 512607680464120
def mw8 : ℤ := 24621988567788
def mw9 : ℤ := 221731803996916
def mw10 : ℤ := 6228282536
def mw11 : ℤ := -355062767435950
def mw12 : ℤ := 463125348829500
def mw13 : ℤ := 7718755813825
def mw14 : ℤ := 138937604648850
def mw15 : ℤ := 23156267441475
def mw16 : ℤ := 92625069765900
def mw17 : ℤ := 46312534882950
def mw18 : ℤ := 30875023255300
def mw19 : ℤ := 69468802324425
def mw20 : ℤ := 1025215360928240
def mw21 : ℤ := 49243977135576
def mw22 : ℤ := 443463607993832
def mw23 : ℤ := 12456565072
def mw24 : ℤ := -710125534871900
def mw25 : ℤ := 926250697659000
def mw26 : ℤ := 185250139531800
def mw27 : ℤ := 15437511627650
def mw28 : ℤ := 128153426394074
def mw29 : ℤ := 6157161200474
def mw30 : ℤ := 55462968347396
def mw31 : ℤ := 3229086446
def mw32 : ℤ := -88765577055166
def mw33 : ℤ := 115781187463260
def mw34 : ℤ := 1929686457721
def mw35 : ℤ := 34734356238978
def mw36 : ℤ := 5789059373163
def mw37 : ℤ := 23156237492652
def mw38 : ℤ := 11578118746326
def mw39 : ℤ := 7718745830884
def mw40 : ℤ := 17367178119489
def mw41 : ℤ := 256306852788148
def mw42 : ℤ := 12314322400948
def mw43 : ℤ := 110925936694792
def mw44 : ℤ := -177531154110332
def mw45 : ℤ := 231562374926520
def mw46 : ℤ := 46312474985304
def mw47 : ℤ := 3859372915442
def mw48 : ℤ := 1025215354364368
def mw49 : ℤ := 49243976820436
def mw50 : ℤ := 443463605154436
def mw51 : ℤ := -710125530325214
def mw52 : ℤ := 926250691728540
def mw53 : ℤ := 15437511528809
def mw54 : ℤ := 277875207518562
def mw55 : ℤ := 46312534586427
def mw56 : ℤ := 185250138345708
def mw57 : ℤ := 92625069172854
def mw58 : ℤ := 61750046115236
def mw59 : ℤ := 138937603759281
def mw60 : ℤ := 2050430708728736
def mw61 : ℤ := 98487953640872
def mw62 : ℤ := 886927210308872
def mw63 : ℤ := -1420251060650428
def mw64 : ℤ := 1852501383457080
def mw65 : ℤ := 370500276691416
def mw66 : ℤ := 30875023057618
def mw67 : ℤ := 1025227404588720
def mw68 : ℤ := 49257289288652
def mw69 : ℤ := 443703743939772
def mw70 : ℤ := 25832691568
def mw71 : ℤ := -710124611894642
def mw72 : ℤ := 926249493775620
def mw73 : ℤ := 15437491562927
def mw74 : ℤ := 277874848132686
def mw75 : ℤ := 46312474688781
def mw76 : ℤ := 185249898755124
def mw77 : ℤ := 92624949377562
def mw78 : ℤ := 61749966251708
def mw79 : ℤ := 138937424066343
def mw80 : ℤ := 2050454809177440
def mw81 : ℤ := 98514578577304
def mw82 : ℤ := 887407487879544
def mw83 : ℤ := -1420249223789284
def mw84 : ℤ := 1852498987551240
def mw85 : ℤ := 370499797510248
def mw86 : ℤ := 30874983125854
def wb0 : Weights := [(2,mw0),(4,mw1),(6,mw2),(7,4922),(8,107),(10,mw3),(11,mw3)]
def wb0q : List (ℤ × Form) := [(mw0,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4922,AlphaZeroCrossRowTable.r7.form),(107,AlphaZeroCrossRowTable.r8.form),(mw3,AlphaZeroCrossRowTable.r10.form),(mw3,AlphaZeroCrossRowTable.r11.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(13,321),(14,mw4),(15,321),(17,321),(18,107),(19,16),(20,642),(21,321)]
def wb1q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r13.form),(mw4,AlphaZeroCrossRowTable.r14.form),(321,AlphaZeroCrossRowTable.r15.form),(321,AlphaZeroCrossRowTable.r17.form),(107,AlphaZeroCrossRowTable.r18.form),(16,AlphaZeroCrossRowTable.r19.form),(642,AlphaZeroCrossRowTable.r20.form),(321,AlphaZeroCrossRowTable.r21.form)]
theorem wb1_scan_active0 : scanOk active0 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active0 : valid rows active0 wb1 = true := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows active0 wb1 wb1q wb1_scan_active0).2
theorem wb1_scan_active1 : scanOk active1 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active1 : valid rows active1 wb1 = true := (scan_valid_pairs rows active1 wb1 wb1q wb1_scan_active1).1
theorem wb1_scan_active2 : scanOk active2 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active2 : valid rows active2 wb1 = true := (scan_valid_pairs rows active2 wb1 wb1q wb1_scan_active2).1
theorem wb1_scan_active3 : scanOk active3 rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_active3 : valid rows active3 wb1 = true := (scan_valid_pairs rows active3 wb1 wb1q wb1_scan_active3).1
def wb2 : Weights := [(2,mw0),(4,mw1),(6,mw2),(7,4922),(8,428),(10,642),(11,mw3)]
def wb2q : List (ℤ × Form) := [(mw0,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4922,AlphaZeroCrossRowTable.r7.form),(428,AlphaZeroCrossRowTable.r8.form),(642,AlphaZeroCrossRowTable.r10.form),(mw3,AlphaZeroCrossRowTable.r11.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(13,321),(14,mw4),(15,321),(17,321),(18,107),(19,16),(20,642)]
def wb3q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r13.form),(mw4,AlphaZeroCrossRowTable.r14.form),(321,AlphaZeroCrossRowTable.r15.form),(321,AlphaZeroCrossRowTable.r17.form),(107,AlphaZeroCrossRowTable.r18.form),(16,AlphaZeroCrossRowTable.r19.form),(642,AlphaZeroCrossRowTable.r20.form)]
theorem wb3_scan_active10 : scanOk active10 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active10 : valid rows active10 wb3 = true := (scan_valid_pairs rows active10 wb3 wb3q wb3_scan_active10).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows active10 wb3 wb3q wb3_scan_active10).2
theorem wb3_scan_active11 : scanOk active11 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active11 : valid rows active11 wb3 = true := (scan_valid_pairs rows active11 wb3 wb3q wb3_scan_active11).1
theorem wb3_scan_active4 : scanOk active4 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active4 : valid rows active4 wb3 = true := (scan_valid_pairs rows active4 wb3 wb3q wb3_scan_active4).1
theorem wb3_scan_active5 : scanOk active5 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active5 : valid rows active5 wb3 = true := (scan_valid_pairs rows active5 wb3 wb3q wb3_scan_active5).1
theorem wb3_scan_active6 : scanOk active6 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active6 : valid rows active6 wb3 = true := (scan_valid_pairs rows active6 wb3 wb3q wb3_scan_active6).1
theorem wb3_scan_active7 : scanOk active7 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active7 : valid rows active7 wb3 = true := (scan_valid_pairs rows active7 wb3 wb3q wb3_scan_active7).1
theorem wb3_scan_active8 : scanOk active8 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active8 : valid rows active8 wb3 = true := (scan_valid_pairs rows active8 wb3 wb3q wb3_scan_active8).1
theorem wb3_scan_active9 : scanOk active9 rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_active9 : valid rows active9 wb3 = true := (scan_valid_pairs rows active9 wb3 wb3q wb3_scan_active9).1
def wb4 : Weights := [(26,mw4)]
def wb4q : List (ℤ × Form) := [(mw4,AlphaZeroCrossRowTable.r26.form)]
theorem wb4_scan_active4 : scanOk active4 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active4 : valid rows active4 wb4 = true := (scan_valid_pairs rows active4 wb4 wb4q wb4_scan_active4).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows active4 wb4 wb4q wb4_scan_active4).2
theorem wb4_scan_active5 : scanOk active5 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active5 : valid rows active5 wb4 = true := (scan_valid_pairs rows active5 wb4 wb4q wb4_scan_active5).1
theorem wb4_scan_active6 : scanOk active6 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active6 : valid rows active6 wb4 = true := (scan_valid_pairs rows active6 wb4 wb4q wb4_scan_active6).1
theorem wb4_scan_active7 : scanOk active7 rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_active7 : valid rows active7 wb4 = true := (scan_valid_pairs rows active7 wb4 wb4q wb4_scan_active7).1
def wb5 : Weights := [(2,mw0),(4,mw1),(6,mw2),(7,4922),(8,107),(9,321),(10,mw4),(11,mw3)]
def wb5q : List (ℤ × Form) := [(mw0,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4922,AlphaZeroCrossRowTable.r7.form),(107,AlphaZeroCrossRowTable.r8.form),(321,AlphaZeroCrossRowTable.r9.form),(mw4,AlphaZeroCrossRowTable.r10.form),(mw3,AlphaZeroCrossRowTable.r11.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(27,321)]
def wb6q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r27.form)]
theorem wb6_scan_active10 : scanOk active10 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active10 : valid rows active10 wb6 = true := (scan_valid_pairs rows active10 wb6 wb6q wb6_scan_active10).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows active10 wb6 wb6q wb6_scan_active10).2
theorem wb6_scan_active11 : scanOk active11 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active11 : valid rows active11 wb6 = true := (scan_valid_pairs rows active11 wb6 wb6q wb6_scan_active11).1
theorem wb6_scan_active8 : scanOk active8 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active8 : valid rows active8 wb6 = true := (scan_valid_pairs rows active8 wb6 wb6q wb6_scan_active8).1
theorem wb6_scan_active9 : scanOk active9 rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_active9 : valid rows active9 wb6 = true := (scan_valid_pairs rows active9 wb6 wb6q wb6_scan_active9).1
def wb7 : Weights := [(2,mw0),(4,mw1),(6,mw2),(7,4922),(8,107),(10,963),(11,mw3)]
def wb7q : List (ℤ × Form) := [(mw0,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4922,AlphaZeroCrossRowTable.r7.form),(107,AlphaZeroCrossRowTable.r8.form),(963,AlphaZeroCrossRowTable.r10.form),(mw3,AlphaZeroCrossRowTable.r11.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(12,321),(13,321),(14,mw4),(15,321),(17,321),(18,107),(19,16),(21,321)]
def wb8q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r12.form),(321,AlphaZeroCrossRowTable.r13.form),(mw4,AlphaZeroCrossRowTable.r14.form),(321,AlphaZeroCrossRowTable.r15.form),(321,AlphaZeroCrossRowTable.r17.form),(107,AlphaZeroCrossRowTable.r18.form),(16,AlphaZeroCrossRowTable.r19.form),(321,AlphaZeroCrossRowTable.r21.form)]
theorem wb8_scan_active12 : scanOk active12 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active12 : valid rows active12 wb8 = true := (scan_valid_pairs rows active12 wb8 wb8q wb8_scan_active12).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows active12 wb8 wb8q wb8_scan_active12).2
theorem wb8_scan_active13 : scanOk active13 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active13 : valid rows active13 wb8 = true := (scan_valid_pairs rows active13 wb8 wb8q wb8_scan_active13).1
theorem wb8_scan_active14 : scanOk active14 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active14 : valid rows active14 wb8 = true := (scan_valid_pairs rows active14 wb8 wb8q wb8_scan_active14).1
theorem wb8_scan_active15 : scanOk active15 rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_active15 : valid rows active15 wb8 = true := (scan_valid_pairs rows active15 wb8 wb8q wb8_scan_active15).1
def wb9 : Weights := [(28,642)]
def wb9q : List (ℤ × Form) := [(642,AlphaZeroCrossRowTable.r28.form)]
theorem wb9_scan_active12 : scanOk active12 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active12 : valid rows active12 wb9 = true := (scan_valid_pairs rows active12 wb9 wb9q wb9_scan_active12).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows active12 wb9 wb9q wb9_scan_active12).2
theorem wb9_scan_active13 : scanOk active13 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active13 : valid rows active13 wb9 = true := (scan_valid_pairs rows active13 wb9 wb9q wb9_scan_active13).1
theorem wb9_scan_active14 : scanOk active14 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active14 : valid rows active14 wb9 = true := (scan_valid_pairs rows active14 wb9 wb9q wb9_scan_active14).1
theorem wb9_scan_active15 : scanOk active15 rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_active15 : valid rows active15 wb9 = true := (scan_valid_pairs rows active15 wb9 wb9q wb9_scan_active15).1
def wb10 : Weights := [(2,65968),(4,6848),(6,-6848),(7,9844),(8,856),(11,4173)]
def wb10q : List (ℤ × Form) := [(65968,AlphaZeroCrossRowTable.r2.form),(6848,AlphaZeroCrossRowTable.r4.form),(-6848,AlphaZeroCrossRowTable.r6.form),(9844,AlphaZeroCrossRowTable.r7.form),(856,AlphaZeroCrossRowTable.r8.form),(4173,AlphaZeroCrossRowTable.r11.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(12,321),(13,642),(14,2568),(15,642),(17,642),(18,214),(19,32),(22,321)]
def wb11q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r12.form),(642,AlphaZeroCrossRowTable.r13.form),(2568,AlphaZeroCrossRowTable.r14.form),(642,AlphaZeroCrossRowTable.r15.form),(642,AlphaZeroCrossRowTable.r17.form),(214,AlphaZeroCrossRowTable.r18.form),(32,AlphaZeroCrossRowTable.r19.form),(321,AlphaZeroCrossRowTable.r22.form)]
theorem wb11_scan_active16 : scanOk active16 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active16 : valid rows active16 wb11 = true := (scan_valid_pairs rows active16 wb11 wb11q wb11_scan_active16).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows active16 wb11 wb11q wb11_scan_active16).2
theorem wb11_scan_active17 : scanOk active17 rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_active17 : valid rows active17 wb11 = true := (scan_valid_pairs rows active17 wb11 wb11q wb11_scan_active17).1
def wb12 : Weights := [(26,2568),(28,963)]
def wb12q : List (ℤ × Form) := [(2568,AlphaZeroCrossRowTable.r26.form),(963,AlphaZeroCrossRowTable.r28.form)]
theorem wb12_scan_active16 : scanOk active16 rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_active16 : valid rows active16 wb12 = true := (scan_valid_pairs rows active16 wb12 wb12q wb12_scan_active16).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows active16 wb12 wb12q wb12_scan_active16).2
theorem wb12_scan_active17 : scanOk active17 rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_active17 : valid rows active17 wb12 = true := (scan_valid_pairs rows active17 wb12 wb12q wb12_scan_active17).1
def wb13 : Weights := [(2,mw0),(4,mw1),(6,mw2),(7,4922),(8,107),(9,321),(10,321),(11,mw3)]
def wb13q : List (ℤ × Form) := [(mw0,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4922,AlphaZeroCrossRowTable.r7.form),(107,AlphaZeroCrossRowTable.r8.form),(321,AlphaZeroCrossRowTable.r9.form),(321,AlphaZeroCrossRowTable.r10.form),(mw3,AlphaZeroCrossRowTable.r11.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(12,321),(13,321),(14,mw4),(15,321),(17,321),(18,107),(19,16)]
def wb14q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r12.form),(321,AlphaZeroCrossRowTable.r13.form),(mw4,AlphaZeroCrossRowTable.r14.form),(321,AlphaZeroCrossRowTable.r15.form),(321,AlphaZeroCrossRowTable.r17.form),(107,AlphaZeroCrossRowTable.r18.form),(16,AlphaZeroCrossRowTable.r19.form)]
theorem wb14_scan_active20 : scanOk active20 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active20 : valid rows active20 wb14 = true := (scan_valid_pairs rows active20 wb14 wb14q wb14_scan_active20).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows active20 wb14 wb14q wb14_scan_active20).2
theorem wb14_scan_active21 : scanOk active21 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active21 : valid rows active21 wb14 = true := (scan_valid_pairs rows active21 wb14 wb14q wb14_scan_active21).1
theorem wb14_scan_active22 : scanOk active22 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active22 : valid rows active22 wb14 = true := (scan_valid_pairs rows active22 wb14 wb14q wb14_scan_active22).1
theorem wb14_scan_active23 : scanOk active23 rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_active23 : valid rows active23 wb14 = true := (scan_valid_pairs rows active23 wb14 wb14q wb14_scan_active23).1
def wb15 : Weights := [(27,321),(28,642)]
def wb15q : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r27.form),(642,AlphaZeroCrossRowTable.r28.form)]
theorem wb15_scan_active20 : scanOk active20 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active20 : valid rows active20 wb15 = true := (scan_valid_pairs rows active20 wb15 wb15q wb15_scan_active20).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows active20 wb15 wb15q wb15_scan_active20).2
theorem wb15_scan_active21 : scanOk active21 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active21 : valid rows active21 wb15 = true := (scan_valid_pairs rows active21 wb15 wb15q wb15_scan_active21).1
theorem wb15_scan_active22 : scanOk active22 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active22 : valid rows active22 wb15 = true := (scan_valid_pairs rows active22 wb15 wb15q wb15_scan_active22).1
theorem wb15_scan_active23 : scanOk active23 rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_active23 : valid rows active23 wb15 = true := (scan_valid_pairs rows active23 wb15 wb15q wb15_scan_active23).1
def wb16 : Weights := [(2,mw5),(4,1712),(5,8),(6,mw6),(7,2446),(8,53),(10,954),(11,954)]
def wb16q : List (ℤ × Form) := [(mw5,AlphaZeroCrossRowTable.r2.form),(1712,AlphaZeroCrossRowTable.r4.form),(8,AlphaZeroCrossRowTable.r5.form),(mw6,AlphaZeroCrossRowTable.r6.form),(2446,AlphaZeroCrossRowTable.r7.form),(53,AlphaZeroCrossRowTable.r8.form),(954,AlphaZeroCrossRowTable.r10.form),(954,AlphaZeroCrossRowTable.r11.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(13,159),(14,636),(15,159),(17,159),(18,53),(20,318),(21,159)]
def wb17q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r13.form),(636,AlphaZeroCrossRowTable.r14.form),(159,AlphaZeroCrossRowTable.r15.form),(159,AlphaZeroCrossRowTable.r17.form),(53,AlphaZeroCrossRowTable.r18.form),(318,AlphaZeroCrossRowTable.r20.form),(159,AlphaZeroCrossRowTable.r21.form)]
theorem wb17_scan_active24 : scanOk active24 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active24 : valid rows active24 wb17 = true := (scan_valid_pairs rows active24 wb17 wb17q wb17_scan_active24).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows active24 wb17 wb17q wb17_scan_active24).2
theorem wb17_scan_active25 : scanOk active25 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active25 : valid rows active25 wb17 = true := (scan_valid_pairs rows active25 wb17 wb17q wb17_scan_active25).1
theorem wb17_scan_active26 : scanOk active26 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active26 : valid rows active26 wb17 = true := (scan_valid_pairs rows active26 wb17 wb17q wb17_scan_active26).1
theorem wb17_scan_active27 : scanOk active27 rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_active27 : valid rows active27 wb17 = true := (scan_valid_pairs rows active27 wb17 wb17q wb17_scan_active27).1
def wb18 : Weights := [(29,8)]
def wb18q : List (ℤ × Form) := [(8,AlphaZeroCrossRowTable.r29.form)]
theorem wb18_scan_active24 : scanOk active24 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active24 : valid rows active24 wb18 = true := (scan_valid_pairs rows active24 wb18 wb18q wb18_scan_active24).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows active24 wb18 wb18q wb18_scan_active24).2
theorem wb18_scan_active25 : scanOk active25 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active25 : valid rows active25 wb18 = true := (scan_valid_pairs rows active25 wb18 wb18q wb18_scan_active25).1
theorem wb18_scan_active26 : scanOk active26 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active26 : valid rows active26 wb18 = true := (scan_valid_pairs rows active26 wb18 wb18q wb18_scan_active26).1
theorem wb18_scan_active27 : scanOk active27 rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_active27 : valid rows active27 wb18 = true := (scan_valid_pairs rows active27 wb18 wb18q wb18_scan_active27).1
def wb19 : Weights := [(2,mw5),(4,1712),(5,8),(6,mw6),(7,2446),(8,212),(10,318),(11,954)]
def wb19q : List (ℤ × Form) := [(mw5,AlphaZeroCrossRowTable.r2.form),(1712,AlphaZeroCrossRowTable.r4.form),(8,AlphaZeroCrossRowTable.r5.form),(mw6,AlphaZeroCrossRowTable.r6.form),(2446,AlphaZeroCrossRowTable.r7.form),(212,AlphaZeroCrossRowTable.r8.form),(318,AlphaZeroCrossRowTable.r10.form),(954,AlphaZeroCrossRowTable.r11.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(13,159),(14,636),(15,159),(17,159),(18,53),(20,318)]
def wb20q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r13.form),(636,AlphaZeroCrossRowTable.r14.form),(159,AlphaZeroCrossRowTable.r15.form),(159,AlphaZeroCrossRowTable.r17.form),(53,AlphaZeroCrossRowTable.r18.form),(318,AlphaZeroCrossRowTable.r20.form)]
theorem wb20_scan_active28 : scanOk active28 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active28 : valid rows active28 wb20 = true := (scan_valid_pairs rows active28 wb20 wb20q wb20_scan_active28).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows active28 wb20 wb20q wb20_scan_active28).2
theorem wb20_scan_active29 : scanOk active29 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active29 : valid rows active29 wb20 = true := (scan_valid_pairs rows active29 wb20 wb20q wb20_scan_active29).1
theorem wb20_scan_active30 : scanOk active30 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active30 : valid rows active30 wb20 = true := (scan_valid_pairs rows active30 wb20 wb20q wb20_scan_active30).1
theorem wb20_scan_active31 : scanOk active31 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active31 : valid rows active31 wb20 = true := (scan_valid_pairs rows active31 wb20 wb20q wb20_scan_active31).1
theorem wb20_scan_active32 : scanOk active32 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active32 : valid rows active32 wb20 = true := (scan_valid_pairs rows active32 wb20 wb20q wb20_scan_active32).1
theorem wb20_scan_active33 : scanOk active33 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active33 : valid rows active33 wb20 = true := (scan_valid_pairs rows active33 wb20 wb20q wb20_scan_active33).1
theorem wb20_scan_active34 : scanOk active34 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active34 : valid rows active34 wb20 = true := (scan_valid_pairs rows active34 wb20 wb20q wb20_scan_active34).1
theorem wb20_scan_active35 : scanOk active35 rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_active35 : valid rows active35 wb20 = true := (scan_valid_pairs rows active35 wb20 wb20q wb20_scan_active35).1
def wb21 : Weights := [(26,636),(29,8)]
def wb21q : List (ℤ × Form) := [(636,AlphaZeroCrossRowTable.r26.form),(8,AlphaZeroCrossRowTable.r29.form)]
theorem wb21_scan_active28 : scanOk active28 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active28 : valid rows active28 wb21 = true := (scan_valid_pairs rows active28 wb21 wb21q wb21_scan_active28).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows active28 wb21 wb21q wb21_scan_active28).2
theorem wb21_scan_active29 : scanOk active29 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active29 : valid rows active29 wb21 = true := (scan_valid_pairs rows active29 wb21 wb21q wb21_scan_active29).1
theorem wb21_scan_active30 : scanOk active30 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active30 : valid rows active30 wb21 = true := (scan_valid_pairs rows active30 wb21 wb21q wb21_scan_active30).1
theorem wb21_scan_active31 : scanOk active31 rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_active31 : valid rows active31 wb21 = true := (scan_valid_pairs rows active31 wb21 wb21q wb21_scan_active31).1
def wb22 : Weights := [(2,mw5),(4,1712),(5,8),(6,mw6),(7,2446),(8,53),(9,159),(10,636),(11,954)]
def wb22q : List (ℤ × Form) := [(mw5,AlphaZeroCrossRowTable.r2.form),(1712,AlphaZeroCrossRowTable.r4.form),(8,AlphaZeroCrossRowTable.r5.form),(mw6,AlphaZeroCrossRowTable.r6.form),(2446,AlphaZeroCrossRowTable.r7.form),(53,AlphaZeroCrossRowTable.r8.form),(159,AlphaZeroCrossRowTable.r9.form),(636,AlphaZeroCrossRowTable.r10.form),(954,AlphaZeroCrossRowTable.r11.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(27,159),(29,8)]
def wb23q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r27.form),(8,AlphaZeroCrossRowTable.r29.form)]
theorem wb23_scan_active32 : scanOk active32 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active32 : valid rows active32 wb23 = true := (scan_valid_pairs rows active32 wb23 wb23q wb23_scan_active32).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows active32 wb23 wb23q wb23_scan_active32).2
theorem wb23_scan_active33 : scanOk active33 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active33 : valid rows active33 wb23 = true := (scan_valid_pairs rows active33 wb23 wb23q wb23_scan_active33).1
theorem wb23_scan_active34 : scanOk active34 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active34 : valid rows active34 wb23 = true := (scan_valid_pairs rows active34 wb23 wb23q wb23_scan_active34).1
theorem wb23_scan_active35 : scanOk active35 rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_active35 : valid rows active35 wb23 = true := (scan_valid_pairs rows active35 wb23 wb23q wb23_scan_active35).1
def wb24 : Weights := [(2,mw5),(4,1712),(5,8),(6,mw6),(7,2446),(8,53),(10,477),(11,954)]
def wb24q : List (ℤ × Form) := [(mw5,AlphaZeroCrossRowTable.r2.form),(1712,AlphaZeroCrossRowTable.r4.form),(8,AlphaZeroCrossRowTable.r5.form),(mw6,AlphaZeroCrossRowTable.r6.form),(2446,AlphaZeroCrossRowTable.r7.form),(53,AlphaZeroCrossRowTable.r8.form),(477,AlphaZeroCrossRowTable.r10.form),(954,AlphaZeroCrossRowTable.r11.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(12,159),(13,159),(14,636),(15,159),(17,159),(18,53),(21,159)]
def wb25q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r12.form),(159,AlphaZeroCrossRowTable.r13.form),(636,AlphaZeroCrossRowTable.r14.form),(159,AlphaZeroCrossRowTable.r15.form),(159,AlphaZeroCrossRowTable.r17.form),(53,AlphaZeroCrossRowTable.r18.form),(159,AlphaZeroCrossRowTable.r21.form)]
theorem wb25_scan_active36 : scanOk active36 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active36 : valid rows active36 wb25 = true := (scan_valid_pairs rows active36 wb25 wb25q wb25_scan_active36).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows active36 wb25 wb25q wb25_scan_active36).2
theorem wb25_scan_active37 : scanOk active37 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active37 : valid rows active37 wb25 = true := (scan_valid_pairs rows active37 wb25 wb25q wb25_scan_active37).1
theorem wb25_scan_active38 : scanOk active38 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active38 : valid rows active38 wb25 = true := (scan_valid_pairs rows active38 wb25 wb25q wb25_scan_active38).1
theorem wb25_scan_active39 : scanOk active39 rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_active39 : valid rows active39 wb25 = true := (scan_valid_pairs rows active39 wb25 wb25q wb25_scan_active39).1
def wb26 : Weights := [(28,318),(29,8)]
def wb26q : List (ℤ × Form) := [(318,AlphaZeroCrossRowTable.r28.form),(8,AlphaZeroCrossRowTable.r29.form)]
theorem wb26_scan_active36 : scanOk active36 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active36 : valid rows active36 wb26 = true := (scan_valid_pairs rows active36 wb26 wb26q wb26_scan_active36).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows active36 wb26 wb26q wb26_scan_active36).2
theorem wb26_scan_active37 : scanOk active37 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active37 : valid rows active37 wb26 = true := (scan_valid_pairs rows active37 wb26 wb26q wb26_scan_active37).1
theorem wb26_scan_active38 : scanOk active38 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active38 : valid rows active38 wb26 = true := (scan_valid_pairs rows active38 wb26 wb26q wb26_scan_active38).1
theorem wb26_scan_active39 : scanOk active39 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active39 : valid rows active39 wb26 = true := (scan_valid_pairs rows active39 wb26 wb26q wb26_scan_active39).1
def wb27 : Weights := [(2,32912),(4,mw1),(5,16),(6,mw2),(7,4892),(8,424),(11,2067)]
def wb27q : List (ℤ × Form) := [(32912,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4892,AlphaZeroCrossRowTable.r7.form),(424,AlphaZeroCrossRowTable.r8.form),(2067,AlphaZeroCrossRowTable.r11.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(12,159),(13,318),(14,1272),(15,318),(17,318),(18,106),(22,159)]
def wb28q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r12.form),(318,AlphaZeroCrossRowTable.r13.form),(1272,AlphaZeroCrossRowTable.r14.form),(318,AlphaZeroCrossRowTable.r15.form),(318,AlphaZeroCrossRowTable.r17.form),(106,AlphaZeroCrossRowTable.r18.form),(159,AlphaZeroCrossRowTable.r22.form)]
theorem wb28_scan_active40 : scanOk active40 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active40 : valid rows active40 wb28 = true := (scan_valid_pairs rows active40 wb28 wb28q wb28_scan_active40).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows active40 wb28 wb28q wb28_scan_active40).2
theorem wb28_scan_active41 : scanOk active41 rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_active41 : valid rows active41 wb28 = true := (scan_valid_pairs rows active41 wb28 wb28q wb28_scan_active41).1
def wb29 : Weights := [(26,1272),(28,477),(29,16)]
def wb29q : List (ℤ × Form) := [(1272,AlphaZeroCrossRowTable.r26.form),(477,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
theorem wb29_scan_active40 : scanOk active40 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active40 : valid rows active40 wb29 = true := (scan_valid_pairs rows active40 wb29 wb29q wb29_scan_active40).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows active40 wb29 wb29q wb29_scan_active40).2
theorem wb29_scan_active41 : scanOk active41 rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_active41 : valid rows active41 wb29 = true := (scan_valid_pairs rows active41 wb29 wb29q wb29_scan_active41).1
def wb30 : Weights := [(2,mw5),(4,1712),(5,8),(6,mw6),(7,2446),(8,53),(9,159),(10,159),(11,954)]
def wb30q : List (ℤ × Form) := [(mw5,AlphaZeroCrossRowTable.r2.form),(1712,AlphaZeroCrossRowTable.r4.form),(8,AlphaZeroCrossRowTable.r5.form),(mw6,AlphaZeroCrossRowTable.r6.form),(2446,AlphaZeroCrossRowTable.r7.form),(53,AlphaZeroCrossRowTable.r8.form),(159,AlphaZeroCrossRowTable.r9.form),(159,AlphaZeroCrossRowTable.r10.form),(954,AlphaZeroCrossRowTable.r11.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(12,159),(13,159),(14,636),(15,159),(17,159),(18,53)]
def wb31q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r12.form),(159,AlphaZeroCrossRowTable.r13.form),(636,AlphaZeroCrossRowTable.r14.form),(159,AlphaZeroCrossRowTable.r15.form),(159,AlphaZeroCrossRowTable.r17.form),(53,AlphaZeroCrossRowTable.r18.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(27,159),(28,318),(29,8)]
def wb32q : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r27.form),(318,AlphaZeroCrossRowTable.r28.form),(8,AlphaZeroCrossRowTable.r29.form)]
theorem wb32_scan_active44 : scanOk active44 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active44 : valid rows active44 wb32 = true := (scan_valid_pairs rows active44 wb32 wb32q wb32_scan_active44).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows active44 wb32 wb32q wb32_scan_active44).2
theorem wb32_scan_active45 : scanOk active45 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active45 : valid rows active45 wb32 = true := (scan_valid_pairs rows active45 wb32 wb32q wb32_scan_active45).1
theorem wb32_scan_active46 : scanOk active46 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active46 : valid rows active46 wb32 = true := (scan_valid_pairs rows active46 wb32 wb32q wb32_scan_active46).1
theorem wb32_scan_active47 : scanOk active47 rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_active47 : valid rows active47 wb32 = true := (scan_valid_pairs rows active47 wb32 wb32q wb32_scan_active47).1
def wb33 : Weights := [(0,mw7),(1,mw8),(2,mw9),(3,mw10),(5,mw11),(6,mw12),(8,mw13),(10,mw14),(11,mw14)]
def wb33q : List (ℤ × Form) := [(mw7,AlphaZeroCrossRowTable.r0.form),(mw8,AlphaZeroCrossRowTable.r1.form),(mw9,AlphaZeroCrossRowTable.r2.form),(mw10,AlphaZeroCrossRowTable.r3.form),(mw11,AlphaZeroCrossRowTable.r5.form),(mw12,AlphaZeroCrossRowTable.r6.form),(mw13,AlphaZeroCrossRowTable.r8.form),(mw14,AlphaZeroCrossRowTable.r10.form),(mw14,AlphaZeroCrossRowTable.r11.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(13,mw15),(14,mw16),(15,mw15),(17,mw15),(18,mw13),(20,mw17),(21,mw15)]
def wb34q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r13.form),(mw16,AlphaZeroCrossRowTable.r14.form),(mw15,AlphaZeroCrossRowTable.r15.form),(mw15,AlphaZeroCrossRowTable.r17.form),(mw13,AlphaZeroCrossRowTable.r18.form),(mw17,AlphaZeroCrossRowTable.r20.form),(mw15,AlphaZeroCrossRowTable.r21.form)]
theorem wb34_scan_active48 : scanOk active48 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active48 : valid rows active48 wb34 = true := (scan_valid_pairs rows active48 wb34 wb34q wb34_scan_active48).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows active48 wb34 wb34q wb34_scan_active48).2
theorem wb34_scan_active49 : scanOk active49 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active49 : valid rows active49 wb34 = true := (scan_valid_pairs rows active49 wb34 wb34q wb34_scan_active49).1
theorem wb34_scan_active50 : scanOk active50 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active50 : valid rows active50 wb34 = true := (scan_valid_pairs rows active50 wb34 wb34q wb34_scan_active50).1
theorem wb34_scan_active51 : scanOk active51 rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_active51 : valid rows active51 wb34 = true := (scan_valid_pairs rows active51 wb34 wb34q wb34_scan_active51).1
def wb35 : Weights := [(30,2)]
def wb35q : List (ℤ × Form) := [(2,AlphaZeroCrossRowTable.r30.form)]
theorem wb35_scan_active48 : scanOk active48 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active48 : valid rows active48 wb35 = true := (scan_valid_pairs rows active48 wb35 wb35q wb35_scan_active48).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows active48 wb35 wb35q wb35_scan_active48).2
theorem wb35_scan_active49 : scanOk active49 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active49 : valid rows active49 wb35 = true := (scan_valid_pairs rows active49 wb35 wb35q wb35_scan_active49).1
theorem wb35_scan_active50 : scanOk active50 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active50 : valid rows active50 wb35 = true := (scan_valid_pairs rows active50 wb35 wb35q wb35_scan_active50).1
theorem wb35_scan_active51 : scanOk active51 rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_active51 : valid rows active51 wb35 = true := (scan_valid_pairs rows active51 wb35 wb35q wb35_scan_active51).1
def wb36 : Weights := [(0,mw7),(1,mw8),(2,mw9),(3,mw10),(5,mw11),(6,mw12),(8,mw18),(10,mw17),(11,mw14)]
def wb36q : List (ℤ × Form) := [(mw7,AlphaZeroCrossRowTable.r0.form),(mw8,AlphaZeroCrossRowTable.r1.form),(mw9,AlphaZeroCrossRowTable.r2.form),(mw10,AlphaZeroCrossRowTable.r3.form),(mw11,AlphaZeroCrossRowTable.r5.form),(mw12,AlphaZeroCrossRowTable.r6.form),(mw18,AlphaZeroCrossRowTable.r8.form),(mw17,AlphaZeroCrossRowTable.r10.form),(mw14,AlphaZeroCrossRowTable.r11.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(13,mw15),(14,mw16),(15,mw15),(17,mw15),(18,mw13),(20,mw17)]
def wb37q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r13.form),(mw16,AlphaZeroCrossRowTable.r14.form),(mw15,AlphaZeroCrossRowTable.r15.form),(mw15,AlphaZeroCrossRowTable.r17.form),(mw13,AlphaZeroCrossRowTable.r18.form),(mw17,AlphaZeroCrossRowTable.r20.form)]
theorem wb37_scan_active52 : scanOk active52 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active52 : valid rows active52 wb37 = true := (scan_valid_pairs rows active52 wb37 wb37q wb37_scan_active52).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows active52 wb37 wb37q wb37_scan_active52).2
theorem wb37_scan_active53 : scanOk active53 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active53 : valid rows active53 wb37 = true := (scan_valid_pairs rows active53 wb37 wb37q wb37_scan_active53).1
theorem wb37_scan_active54 : scanOk active54 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active54 : valid rows active54 wb37 = true := (scan_valid_pairs rows active54 wb37 wb37q wb37_scan_active54).1
theorem wb37_scan_active55 : scanOk active55 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active55 : valid rows active55 wb37 = true := (scan_valid_pairs rows active55 wb37 wb37q wb37_scan_active55).1
theorem wb37_scan_active56 : scanOk active56 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active56 : valid rows active56 wb37 = true := (scan_valid_pairs rows active56 wb37 wb37q wb37_scan_active56).1
theorem wb37_scan_active57 : scanOk active57 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active57 : valid rows active57 wb37 = true := (scan_valid_pairs rows active57 wb37 wb37q wb37_scan_active57).1
theorem wb37_scan_active58 : scanOk active58 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active58 : valid rows active58 wb37 = true := (scan_valid_pairs rows active58 wb37 wb37q wb37_scan_active58).1
theorem wb37_scan_active59 : scanOk active59 rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_active59 : valid rows active59 wb37 = true := (scan_valid_pairs rows active59 wb37 wb37q wb37_scan_active59).1
def wb38 : Weights := [(26,mw16),(30,2)]
def wb38q : List (ℤ × Form) := [(mw16,AlphaZeroCrossRowTable.r26.form),(2,AlphaZeroCrossRowTable.r30.form)]
theorem wb38_scan_active52 : scanOk active52 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active52 : valid rows active52 wb38 = true := (scan_valid_pairs rows active52 wb38 wb38q wb38_scan_active52).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows active52 wb38 wb38q wb38_scan_active52).2
theorem wb38_scan_active53 : scanOk active53 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active53 : valid rows active53 wb38 = true := (scan_valid_pairs rows active53 wb38 wb38q wb38_scan_active53).1
theorem wb38_scan_active54 : scanOk active54 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active54 : valid rows active54 wb38 = true := (scan_valid_pairs rows active54 wb38 wb38q wb38_scan_active54).1
theorem wb38_scan_active55 : scanOk active55 rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_active55 : valid rows active55 wb38 = true := (scan_valid_pairs rows active55 wb38 wb38q wb38_scan_active55).1
def wb39 : Weights := [(0,mw7),(1,mw8),(2,mw9),(3,mw10),(5,mw11),(6,mw12),(8,mw13),(9,mw15),(10,mw16),(11,mw14)]
def wb39q : List (ℤ × Form) := [(mw7,AlphaZeroCrossRowTable.r0.form),(mw8,AlphaZeroCrossRowTable.r1.form),(mw9,AlphaZeroCrossRowTable.r2.form),(mw10,AlphaZeroCrossRowTable.r3.form),(mw11,AlphaZeroCrossRowTable.r5.form),(mw12,AlphaZeroCrossRowTable.r6.form),(mw13,AlphaZeroCrossRowTable.r8.form),(mw15,AlphaZeroCrossRowTable.r9.form),(mw16,AlphaZeroCrossRowTable.r10.form),(mw14,AlphaZeroCrossRowTable.r11.form)]
theorem wb39_scan_common : scanOk common rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_common : valid rows common wb39 = true := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).2
def wb40 : Weights := [(27,mw15),(30,2)]
def wb40q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r27.form),(2,AlphaZeroCrossRowTable.r30.form)]
theorem wb40_scan_active56 : scanOk active56 rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_active56 : valid rows active56 wb40 = true := (scan_valid_pairs rows active56 wb40 wb40q wb40_scan_active56).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows active56 wb40 wb40q wb40_scan_active56).2
theorem wb40_scan_active57 : scanOk active57 rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_active57 : valid rows active57 wb40 = true := (scan_valid_pairs rows active57 wb40 wb40q wb40_scan_active57).1
theorem wb40_scan_active58 : scanOk active58 rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_active58 : valid rows active58 wb40 = true := (scan_valid_pairs rows active58 wb40 wb40q wb40_scan_active58).1
theorem wb40_scan_active59 : scanOk active59 rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_active59 : valid rows active59 wb40 = true := (scan_valid_pairs rows active59 wb40 wb40q wb40_scan_active59).1
def wb41 : Weights := [(0,mw7),(1,mw8),(2,mw9),(3,mw10),(5,mw11),(6,mw12),(8,mw13),(10,mw19),(11,mw14)]
def wb41q : List (ℤ × Form) := [(mw7,AlphaZeroCrossRowTable.r0.form),(mw8,AlphaZeroCrossRowTable.r1.form),(mw9,AlphaZeroCrossRowTable.r2.form),(mw10,AlphaZeroCrossRowTable.r3.form),(mw11,AlphaZeroCrossRowTable.r5.form),(mw12,AlphaZeroCrossRowTable.r6.form),(mw13,AlphaZeroCrossRowTable.r8.form),(mw19,AlphaZeroCrossRowTable.r10.form),(mw14,AlphaZeroCrossRowTable.r11.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(12,mw15),(13,mw15),(14,mw16),(15,mw15),(17,mw15),(18,mw13),(21,mw15)]
def wb42q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r12.form),(mw15,AlphaZeroCrossRowTable.r13.form),(mw16,AlphaZeroCrossRowTable.r14.form),(mw15,AlphaZeroCrossRowTable.r15.form),(mw15,AlphaZeroCrossRowTable.r17.form),(mw13,AlphaZeroCrossRowTable.r18.form),(mw15,AlphaZeroCrossRowTable.r21.form)]
theorem wb42_scan_active60 : scanOk active60 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active60 : valid rows active60 wb42 = true := (scan_valid_pairs rows active60 wb42 wb42q wb42_scan_active60).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows active60 wb42 wb42q wb42_scan_active60).2
theorem wb42_scan_active61 : scanOk active61 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active61 : valid rows active61 wb42 = true := (scan_valid_pairs rows active61 wb42 wb42q wb42_scan_active61).1
theorem wb42_scan_active62 : scanOk active62 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active62 : valid rows active62 wb42 = true := (scan_valid_pairs rows active62 wb42 wb42q wb42_scan_active62).1
theorem wb42_scan_active63 : scanOk active63 rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_active63 : valid rows active63 wb42 = true := (scan_valid_pairs rows active63 wb42 wb42q wb42_scan_active63).1
def wb43 : Weights := [(28,mw17),(30,2)]
def wb43q : List (ℤ × Form) := [(mw17,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r30.form)]
theorem wb43_scan_active60 : scanOk active60 rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_active60 : valid rows active60 wb43 = true := (scan_valid_pairs rows active60 wb43 wb43q wb43_scan_active60).1
theorem wb43q_eq : pairs rows wb43 = wb43q := (scan_valid_pairs rows active60 wb43 wb43q wb43_scan_active60).2
theorem wb43_scan_active61 : scanOk active61 rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_active61 : valid rows active61 wb43 = true := (scan_valid_pairs rows active61 wb43 wb43q wb43_scan_active61).1
theorem wb43_scan_active62 : scanOk active62 rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_active62 : valid rows active62 wb43 = true := (scan_valid_pairs rows active62 wb43 wb43q wb43_scan_active62).1
theorem wb43_scan_active63 : scanOk active63 rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_active63 : valid rows active63 wb43 = true := (scan_valid_pairs rows active63 wb43 wb43q wb43_scan_active63).1
def wb44 : Weights := [(0,mw20),(1,mw21),(2,mw22),(3,mw23),(5,mw24),(6,mw25),(8,61750046510600),(11,301031476739175)]
def wb44q : List (ℤ × Form) := [(mw20,AlphaZeroCrossRowTable.r0.form),(mw21,AlphaZeroCrossRowTable.r1.form),(mw22,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw24,AlphaZeroCrossRowTable.r5.form),(mw25,AlphaZeroCrossRowTable.r6.form),(61750046510600,AlphaZeroCrossRowTable.r8.form),(301031476739175,AlphaZeroCrossRowTable.r11.form)]
theorem wb44_scan_common : scanOk common rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_common : valid rows common wb44 = true := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).1
theorem wb44q_eq : pairs rows wb44 = wb44q := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).2
def wb45 : Weights := [(12,mw15),(13,mw17),(14,mw26),(15,mw17),(17,mw17),(18,mw27),(22,mw15)]
def wb45q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r12.form),(mw17,AlphaZeroCrossRowTable.r13.form),(mw26,AlphaZeroCrossRowTable.r14.form),(mw17,AlphaZeroCrossRowTable.r15.form),(mw17,AlphaZeroCrossRowTable.r17.form),(mw27,AlphaZeroCrossRowTable.r18.form),(mw15,AlphaZeroCrossRowTable.r22.form)]
theorem wb45_scan_active64 : scanOk active64 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active64 : valid rows active64 wb45 = true := (scan_valid_pairs rows active64 wb45 wb45q wb45_scan_active64).1
theorem wb45q_eq : pairs rows wb45 = wb45q := (scan_valid_pairs rows active64 wb45 wb45q wb45_scan_active64).2
theorem wb45_scan_active65 : scanOk active65 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active65 : valid rows active65 wb45 = true := (scan_valid_pairs rows active65 wb45 wb45q wb45_scan_active65).1
def wb46 : Weights := [(26,mw26),(28,mw19),(30,4)]
def wb46q : List (ℤ × Form) := [(mw26,AlphaZeroCrossRowTable.r26.form),(mw19,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r30.form)]
theorem wb46_scan_active64 : scanOk active64 rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_active64 : valid rows active64 wb46 = true := (scan_valid_pairs rows active64 wb46 wb46q wb46_scan_active64).1
theorem wb46q_eq : pairs rows wb46 = wb46q := (scan_valid_pairs rows active64 wb46 wb46q wb46_scan_active64).2
theorem wb46_scan_active65 : scanOk active65 rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_active65 : valid rows active65 wb46 = true := (scan_valid_pairs rows active65 wb46 wb46q wb46_scan_active65).1
def wb47 : Weights := [(0,mw7),(1,mw8),(2,mw9),(3,mw10),(5,mw11),(6,mw12),(8,mw13),(9,mw15),(10,mw15),(11,mw14)]
def wb47q : List (ℤ × Form) := [(mw7,AlphaZeroCrossRowTable.r0.form),(mw8,AlphaZeroCrossRowTable.r1.form),(mw9,AlphaZeroCrossRowTable.r2.form),(mw10,AlphaZeroCrossRowTable.r3.form),(mw11,AlphaZeroCrossRowTable.r5.form),(mw12,AlphaZeroCrossRowTable.r6.form),(mw13,AlphaZeroCrossRowTable.r8.form),(mw15,AlphaZeroCrossRowTable.r9.form),(mw15,AlphaZeroCrossRowTable.r10.form),(mw14,AlphaZeroCrossRowTable.r11.form)]
theorem wb47_scan_common : scanOk common rows.toList 0 wb47 wb47q = true := by decide +kernel
theorem wb47_valid_common : valid rows common wb47 = true := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).1
theorem wb47q_eq : pairs rows wb47 = wb47q := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).2
def wb48 : Weights := [(12,mw15),(13,mw15),(14,mw16),(15,mw15),(17,mw15),(18,mw13)]
def wb48q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r12.form),(mw15,AlphaZeroCrossRowTable.r13.form),(mw16,AlphaZeroCrossRowTable.r14.form),(mw15,AlphaZeroCrossRowTable.r15.form),(mw15,AlphaZeroCrossRowTable.r17.form),(mw13,AlphaZeroCrossRowTable.r18.form)]
theorem wb48_scan_common : scanOk common rows.toList 0 wb48 wb48q = true := by decide +kernel
theorem wb48_valid_common : valid rows common wb48 = true := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).1
theorem wb48q_eq : pairs rows wb48 = wb48q := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).2
def wb49 : Weights := [(27,mw15),(28,mw17),(30,2)]
def wb49q : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r27.form),(mw17,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r30.form)]
theorem wb49_scan_active68 : scanOk active68 rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_active68 : valid rows active68 wb49 = true := (scan_valid_pairs rows active68 wb49 wb49q wb49_scan_active68).1
theorem wb49q_eq : pairs rows wb49 = wb49q := (scan_valid_pairs rows active68 wb49 wb49q wb49_scan_active68).2
theorem wb49_scan_active69 : scanOk active69 rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_active69 : valid rows active69 wb49 = true := (scan_valid_pairs rows active69 wb49 wb49q wb49_scan_active69).1
theorem wb49_scan_active70 : scanOk active70 rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_active70 : valid rows active70 wb49 = true := (scan_valid_pairs rows active70 wb49 wb49q wb49_scan_active70).1
theorem wb49_scan_active71 : scanOk active71 rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_active71 : valid rows active71 wb49 = true := (scan_valid_pairs rows active71 wb49 wb49q wb49_scan_active71).1
def wb50 : Weights := [(0,mw28),(1,mw29),(2,mw30),(3,mw31),(5,mw32),(6,mw33),(8,mw34),(10,mw35),(11,mw35)]
def wb50q : List (ℤ × Form) := [(mw28,AlphaZeroCrossRowTable.r0.form),(mw29,AlphaZeroCrossRowTable.r1.form),(mw30,AlphaZeroCrossRowTable.r2.form),(mw31,AlphaZeroCrossRowTable.r3.form),(mw32,AlphaZeroCrossRowTable.r5.form),(mw33,AlphaZeroCrossRowTable.r6.form),(mw34,AlphaZeroCrossRowTable.r8.form),(mw35,AlphaZeroCrossRowTable.r10.form),(mw35,AlphaZeroCrossRowTable.r11.form)]
theorem wb50_scan_common : scanOk common rows.toList 0 wb50 wb50q = true := by decide +kernel
theorem wb50_valid_common : valid rows common wb50 = true := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).1
theorem wb50q_eq : pairs rows wb50 = wb50q := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).2
def wb51 : Weights := [(13,mw36),(14,mw37),(15,mw36),(17,mw36),(18,mw34),(20,mw38),(21,mw36)]
def wb51q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r13.form),(mw37,AlphaZeroCrossRowTable.r14.form),(mw36,AlphaZeroCrossRowTable.r15.form),(mw36,AlphaZeroCrossRowTable.r17.form),(mw34,AlphaZeroCrossRowTable.r18.form),(mw38,AlphaZeroCrossRowTable.r20.form),(mw36,AlphaZeroCrossRowTable.r21.form)]
theorem wb51_scan_active72 : scanOk active72 rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_active72 : valid rows active72 wb51 = true := (scan_valid_pairs rows active72 wb51 wb51q wb51_scan_active72).1
theorem wb51q_eq : pairs rows wb51 = wb51q := (scan_valid_pairs rows active72 wb51 wb51q wb51_scan_active72).2
theorem wb51_scan_active73 : scanOk active73 rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_active73 : valid rows active73 wb51 = true := (scan_valid_pairs rows active73 wb51 wb51q wb51_scan_active73).1
theorem wb51_scan_active74 : scanOk active74 rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_active74 : valid rows active74 wb51 = true := (scan_valid_pairs rows active74 wb51 wb51q wb51_scan_active74).1
theorem wb51_scan_active75 : scanOk active75 rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_active75 : valid rows active75 wb51 = true := (scan_valid_pairs rows active75 wb51 wb51q wb51_scan_active75).1
def wb52 : Weights := [(31,2)]
def wb52q : List (ℤ × Form) := [(2,AlphaZeroCrossRowTable.r31.form)]
theorem wb52_scan_active72 : scanOk active72 rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_active72 : valid rows active72 wb52 = true := (scan_valid_pairs rows active72 wb52 wb52q wb52_scan_active72).1
theorem wb52q_eq : pairs rows wb52 = wb52q := (scan_valid_pairs rows active72 wb52 wb52q wb52_scan_active72).2
theorem wb52_scan_active73 : scanOk active73 rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_active73 : valid rows active73 wb52 = true := (scan_valid_pairs rows active73 wb52 wb52q wb52_scan_active73).1
theorem wb52_scan_active74 : scanOk active74 rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_active74 : valid rows active74 wb52 = true := (scan_valid_pairs rows active74 wb52 wb52q wb52_scan_active74).1
theorem wb52_scan_active75 : scanOk active75 rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_active75 : valid rows active75 wb52 = true := (scan_valid_pairs rows active75 wb52 wb52q wb52_scan_active75).1
def wb53 : Weights := [(0,mw28),(1,mw29),(2,mw30),(3,mw31),(5,mw32),(6,mw33),(8,mw39),(10,mw38),(11,mw35)]
def wb53q : List (ℤ × Form) := [(mw28,AlphaZeroCrossRowTable.r0.form),(mw29,AlphaZeroCrossRowTable.r1.form),(mw30,AlphaZeroCrossRowTable.r2.form),(mw31,AlphaZeroCrossRowTable.r3.form),(mw32,AlphaZeroCrossRowTable.r5.form),(mw33,AlphaZeroCrossRowTable.r6.form),(mw39,AlphaZeroCrossRowTable.r8.form),(mw38,AlphaZeroCrossRowTable.r10.form),(mw35,AlphaZeroCrossRowTable.r11.form)]
theorem wb53_scan_common : scanOk common rows.toList 0 wb53 wb53q = true := by decide +kernel
theorem wb53_valid_common : valid rows common wb53 = true := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).1
theorem wb53q_eq : pairs rows wb53 = wb53q := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).2
def wb54 : Weights := [(13,mw36),(14,mw37),(15,mw36),(17,mw36),(18,mw34),(20,mw38)]
def wb54q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r13.form),(mw37,AlphaZeroCrossRowTable.r14.form),(mw36,AlphaZeroCrossRowTable.r15.form),(mw36,AlphaZeroCrossRowTable.r17.form),(mw34,AlphaZeroCrossRowTable.r18.form),(mw38,AlphaZeroCrossRowTable.r20.form)]
theorem wb54_scan_active76 : scanOk active76 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active76 : valid rows active76 wb54 = true := (scan_valid_pairs rows active76 wb54 wb54q wb54_scan_active76).1
theorem wb54q_eq : pairs rows wb54 = wb54q := (scan_valid_pairs rows active76 wb54 wb54q wb54_scan_active76).2
theorem wb54_scan_active77 : scanOk active77 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active77 : valid rows active77 wb54 = true := (scan_valid_pairs rows active77 wb54 wb54q wb54_scan_active77).1
theorem wb54_scan_active78 : scanOk active78 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active78 : valid rows active78 wb54 = true := (scan_valid_pairs rows active78 wb54 wb54q wb54_scan_active78).1
theorem wb54_scan_active79 : scanOk active79 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active79 : valid rows active79 wb54 = true := (scan_valid_pairs rows active79 wb54 wb54q wb54_scan_active79).1
theorem wb54_scan_active80 : scanOk active80 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active80 : valid rows active80 wb54 = true := (scan_valid_pairs rows active80 wb54 wb54q wb54_scan_active80).1
theorem wb54_scan_active81 : scanOk active81 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active81 : valid rows active81 wb54 = true := (scan_valid_pairs rows active81 wb54 wb54q wb54_scan_active81).1
theorem wb54_scan_active82 : scanOk active82 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active82 : valid rows active82 wb54 = true := (scan_valid_pairs rows active82 wb54 wb54q wb54_scan_active82).1
theorem wb54_scan_active83 : scanOk active83 rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_active83 : valid rows active83 wb54 = true := (scan_valid_pairs rows active83 wb54 wb54q wb54_scan_active83).1
def wb55 : Weights := [(26,mw37),(31,2)]
def wb55q : List (ℤ × Form) := [(mw37,AlphaZeroCrossRowTable.r26.form),(2,AlphaZeroCrossRowTable.r31.form)]
theorem wb55_scan_active76 : scanOk active76 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active76 : valid rows active76 wb55 = true := (scan_valid_pairs rows active76 wb55 wb55q wb55_scan_active76).1
theorem wb55q_eq : pairs rows wb55 = wb55q := (scan_valid_pairs rows active76 wb55 wb55q wb55_scan_active76).2
theorem wb55_scan_active77 : scanOk active77 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active77 : valid rows active77 wb55 = true := (scan_valid_pairs rows active77 wb55 wb55q wb55_scan_active77).1
theorem wb55_scan_active78 : scanOk active78 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active78 : valid rows active78 wb55 = true := (scan_valid_pairs rows active78 wb55 wb55q wb55_scan_active78).1
theorem wb55_scan_active79 : scanOk active79 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active79 : valid rows active79 wb55 = true := (scan_valid_pairs rows active79 wb55 wb55q wb55_scan_active79).1
def wb56 : Weights := [(0,mw28),(1,mw29),(2,mw30),(3,mw31),(5,mw32),(6,mw33),(8,mw34),(9,mw36),(10,mw37),(11,mw35)]
def wb56q : List (ℤ × Form) := [(mw28,AlphaZeroCrossRowTable.r0.form),(mw29,AlphaZeroCrossRowTable.r1.form),(mw30,AlphaZeroCrossRowTable.r2.form),(mw31,AlphaZeroCrossRowTable.r3.form),(mw32,AlphaZeroCrossRowTable.r5.form),(mw33,AlphaZeroCrossRowTable.r6.form),(mw34,AlphaZeroCrossRowTable.r8.form),(mw36,AlphaZeroCrossRowTable.r9.form),(mw37,AlphaZeroCrossRowTable.r10.form),(mw35,AlphaZeroCrossRowTable.r11.form)]
theorem wb56_scan_common : scanOk common rows.toList 0 wb56 wb56q = true := by decide +kernel
theorem wb56_valid_common : valid rows common wb56 = true := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).1
theorem wb56q_eq : pairs rows wb56 = wb56q := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).2
def wb57 : Weights := [(27,mw36),(31,2)]
def wb57q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r27.form),(2,AlphaZeroCrossRowTable.r31.form)]
theorem wb57_scan_active80 : scanOk active80 rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_active80 : valid rows active80 wb57 = true := (scan_valid_pairs rows active80 wb57 wb57q wb57_scan_active80).1
theorem wb57q_eq : pairs rows wb57 = wb57q := (scan_valid_pairs rows active80 wb57 wb57q wb57_scan_active80).2
theorem wb57_scan_active81 : scanOk active81 rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_active81 : valid rows active81 wb57 = true := (scan_valid_pairs rows active81 wb57 wb57q wb57_scan_active81).1
theorem wb57_scan_active82 : scanOk active82 rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_active82 : valid rows active82 wb57 = true := (scan_valid_pairs rows active82 wb57 wb57q wb57_scan_active82).1
theorem wb57_scan_active83 : scanOk active83 rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_active83 : valid rows active83 wb57 = true := (scan_valid_pairs rows active83 wb57 wb57q wb57_scan_active83).1
def wb58 : Weights := [(0,mw28),(1,mw29),(2,mw30),(3,mw31),(5,mw32),(6,mw33),(8,mw34),(10,mw40),(11,mw35)]
def wb58q : List (ℤ × Form) := [(mw28,AlphaZeroCrossRowTable.r0.form),(mw29,AlphaZeroCrossRowTable.r1.form),(mw30,AlphaZeroCrossRowTable.r2.form),(mw31,AlphaZeroCrossRowTable.r3.form),(mw32,AlphaZeroCrossRowTable.r5.form),(mw33,AlphaZeroCrossRowTable.r6.form),(mw34,AlphaZeroCrossRowTable.r8.form),(mw40,AlphaZeroCrossRowTable.r10.form),(mw35,AlphaZeroCrossRowTable.r11.form)]
theorem wb58_scan_common : scanOk common rows.toList 0 wb58 wb58q = true := by decide +kernel
theorem wb58_valid_common : valid rows common wb58 = true := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).1
theorem wb58q_eq : pairs rows wb58 = wb58q := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).2
def wb59 : Weights := [(12,mw36),(13,mw36),(14,mw37),(15,mw36),(17,mw36),(18,mw34),(21,mw36)]
def wb59q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r12.form),(mw36,AlphaZeroCrossRowTable.r13.form),(mw37,AlphaZeroCrossRowTable.r14.form),(mw36,AlphaZeroCrossRowTable.r15.form),(mw36,AlphaZeroCrossRowTable.r17.form),(mw34,AlphaZeroCrossRowTable.r18.form),(mw36,AlphaZeroCrossRowTable.r21.form)]
theorem wb59_scan_active84 : scanOk active84 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active84 : valid rows active84 wb59 = true := (scan_valid_pairs rows active84 wb59 wb59q wb59_scan_active84).1
theorem wb59q_eq : pairs rows wb59 = wb59q := (scan_valid_pairs rows active84 wb59 wb59q wb59_scan_active84).2
theorem wb59_scan_active85 : scanOk active85 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active85 : valid rows active85 wb59 = true := (scan_valid_pairs rows active85 wb59 wb59q wb59_scan_active85).1
theorem wb59_scan_active86 : scanOk active86 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active86 : valid rows active86 wb59 = true := (scan_valid_pairs rows active86 wb59 wb59q wb59_scan_active86).1
theorem wb59_scan_active87 : scanOk active87 rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_active87 : valid rows active87 wb59 = true := (scan_valid_pairs rows active87 wb59 wb59q wb59_scan_active87).1
def wb60 : Weights := [(28,mw38),(31,2)]
def wb60q : List (ℤ × Form) := [(mw38,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r31.form)]
theorem wb60_scan_active84 : scanOk active84 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active84 : valid rows active84 wb60 = true := (scan_valid_pairs rows active84 wb60 wb60q wb60_scan_active84).1
theorem wb60q_eq : pairs rows wb60 = wb60q := (scan_valid_pairs rows active84 wb60 wb60q wb60_scan_active84).2
theorem wb60_scan_active85 : scanOk active85 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active85 : valid rows active85 wb60 = true := (scan_valid_pairs rows active85 wb60 wb60q wb60_scan_active85).1
theorem wb60_scan_active86 : scanOk active86 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active86 : valid rows active86 wb60 = true := (scan_valid_pairs rows active86 wb60 wb60q wb60_scan_active86).1
theorem wb60_scan_active87 : scanOk active87 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active87 : valid rows active87 wb60 = true := (scan_valid_pairs rows active87 wb60 wb60q wb60_scan_active87).1
def wb61 : Weights := [(0,mw41),(1,mw42),(2,mw43),(3,6458172892),(5,mw44),(6,mw45),(8,15437491661768),(11,75257771851119)]
def wb61q : List (ℤ × Form) := [(mw41,AlphaZeroCrossRowTable.r0.form),(mw42,AlphaZeroCrossRowTable.r1.form),(mw43,AlphaZeroCrossRowTable.r2.form),(6458172892,AlphaZeroCrossRowTable.r3.form),(mw44,AlphaZeroCrossRowTable.r5.form),(mw45,AlphaZeroCrossRowTable.r6.form),(15437491661768,AlphaZeroCrossRowTable.r8.form),(75257771851119,AlphaZeroCrossRowTable.r11.form)]
theorem wb61_scan_common : scanOk common rows.toList 0 wb61 wb61q = true := by decide +kernel
theorem wb61_valid_common : valid rows common wb61 = true := (scan_valid_pairs rows common wb61 wb61q wb61_scan_common).1
theorem wb61q_eq : pairs rows wb61 = wb61q := (scan_valid_pairs rows common wb61 wb61q wb61_scan_common).2
def wb62 : Weights := [(12,mw36),(13,mw38),(14,mw46),(15,mw38),(17,mw38),(18,mw47),(22,mw36)]
def wb62q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r12.form),(mw38,AlphaZeroCrossRowTable.r13.form),(mw46,AlphaZeroCrossRowTable.r14.form),(mw38,AlphaZeroCrossRowTable.r15.form),(mw38,AlphaZeroCrossRowTable.r17.form),(mw47,AlphaZeroCrossRowTable.r18.form),(mw36,AlphaZeroCrossRowTable.r22.form)]
theorem wb62_scan_active88 : scanOk active88 rows.toList 0 wb62 wb62q = true := by decide +kernel
theorem wb62_valid_active88 : valid rows active88 wb62 = true := (scan_valid_pairs rows active88 wb62 wb62q wb62_scan_active88).1
theorem wb62q_eq : pairs rows wb62 = wb62q := (scan_valid_pairs rows active88 wb62 wb62q wb62_scan_active88).2
theorem wb62_scan_active89 : scanOk active89 rows.toList 0 wb62 wb62q = true := by decide +kernel
theorem wb62_valid_active89 : valid rows active89 wb62 = true := (scan_valid_pairs rows active89 wb62 wb62q wb62_scan_active89).1
def wb63 : Weights := [(26,mw46),(28,mw40),(31,4)]
def wb63q : List (ℤ × Form) := [(mw46,AlphaZeroCrossRowTable.r26.form),(mw40,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r31.form)]
theorem wb63_scan_active88 : scanOk active88 rows.toList 0 wb63 wb63q = true := by decide +kernel
theorem wb63_valid_active88 : valid rows active88 wb63 = true := (scan_valid_pairs rows active88 wb63 wb63q wb63_scan_active88).1
theorem wb63q_eq : pairs rows wb63 = wb63q := (scan_valid_pairs rows active88 wb63 wb63q wb63_scan_active88).2
theorem wb63_scan_active89 : scanOk active89 rows.toList 0 wb63 wb63q = true := by decide +kernel
theorem wb63_valid_active89 : valid rows active89 wb63 = true := (scan_valid_pairs rows active89 wb63 wb63q wb63_scan_active89).1
def wb64 : Weights := [(0,mw28),(1,mw29),(2,mw30),(3,mw31),(5,mw32),(6,mw33),(8,mw34),(9,mw36),(10,mw36),(11,mw35)]
def wb64q : List (ℤ × Form) := [(mw28,AlphaZeroCrossRowTable.r0.form),(mw29,AlphaZeroCrossRowTable.r1.form),(mw30,AlphaZeroCrossRowTable.r2.form),(mw31,AlphaZeroCrossRowTable.r3.form),(mw32,AlphaZeroCrossRowTable.r5.form),(mw33,AlphaZeroCrossRowTable.r6.form),(mw34,AlphaZeroCrossRowTable.r8.form),(mw36,AlphaZeroCrossRowTable.r9.form),(mw36,AlphaZeroCrossRowTable.r10.form),(mw35,AlphaZeroCrossRowTable.r11.form)]
theorem wb64_scan_common : scanOk common rows.toList 0 wb64 wb64q = true := by decide +kernel
theorem wb64_valid_common : valid rows common wb64 = true := (scan_valid_pairs rows common wb64 wb64q wb64_scan_common).1
theorem wb64q_eq : pairs rows wb64 = wb64q := (scan_valid_pairs rows common wb64 wb64q wb64_scan_common).2
def wb65 : Weights := [(12,mw36),(13,mw36),(14,mw37),(15,mw36),(17,mw36),(18,mw34)]
def wb65q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r12.form),(mw36,AlphaZeroCrossRowTable.r13.form),(mw37,AlphaZeroCrossRowTable.r14.form),(mw36,AlphaZeroCrossRowTable.r15.form),(mw36,AlphaZeroCrossRowTable.r17.form),(mw34,AlphaZeroCrossRowTable.r18.form)]
theorem wb65_scan_common : scanOk common rows.toList 0 wb65 wb65q = true := by decide +kernel
theorem wb65_valid_common : valid rows common wb65 = true := (scan_valid_pairs rows common wb65 wb65q wb65_scan_common).1
theorem wb65q_eq : pairs rows wb65 = wb65q := (scan_valid_pairs rows common wb65 wb65q wb65_scan_common).2
def wb66 : Weights := [(27,mw36),(28,mw38),(31,2)]
def wb66q : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r27.form),(mw38,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r31.form)]
theorem wb66_scan_active92 : scanOk active92 rows.toList 0 wb66 wb66q = true := by decide +kernel
theorem wb66_valid_active92 : valid rows active92 wb66 = true := (scan_valid_pairs rows active92 wb66 wb66q wb66_scan_active92).1
theorem wb66q_eq : pairs rows wb66 = wb66q := (scan_valid_pairs rows active92 wb66 wb66q wb66_scan_active92).2
theorem wb66_scan_active93 : scanOk active93 rows.toList 0 wb66 wb66q = true := by decide +kernel
theorem wb66_valid_active93 : valid rows active93 wb66 = true := (scan_valid_pairs rows active93 wb66 wb66q wb66_scan_active93).1
theorem wb66_scan_active94 : scanOk active94 rows.toList 0 wb66 wb66q = true := by decide +kernel
theorem wb66_valid_active94 : valid rows active94 wb66 = true := (scan_valid_pairs rows active94 wb66 wb66q wb66_scan_active94).1
theorem wb66_scan_active95 : scanOk active95 rows.toList 0 wb66 wb66q = true := by decide +kernel
theorem wb66_valid_active95 : valid rows active95 wb66 = true := (scan_valid_pairs rows active95 wb66 wb66q wb66_scan_active95).1
def wb67 : Weights := [(0,mw48),(1,mw49),(2,mw50),(3,mw23),(5,mw51),(6,mw52),(8,mw53),(10,mw54),(11,mw54)]
def wb67q : List (ℤ × Form) := [(mw48,AlphaZeroCrossRowTable.r0.form),(mw49,AlphaZeroCrossRowTable.r1.form),(mw50,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw51,AlphaZeroCrossRowTable.r5.form),(mw52,AlphaZeroCrossRowTable.r6.form),(mw53,AlphaZeroCrossRowTable.r8.form),(mw54,AlphaZeroCrossRowTable.r10.form),(mw54,AlphaZeroCrossRowTable.r11.form)]
theorem wb67_scan_common : scanOk common rows.toList 0 wb67 wb67q = true := by decide +kernel
theorem wb67_valid_common : valid rows common wb67 = true := (scan_valid_pairs rows common wb67 wb67q wb67_scan_common).1
theorem wb67q_eq : pairs rows wb67 = wb67q := (scan_valid_pairs rows common wb67 wb67q wb67_scan_common).2
def wb68 : Weights := [(13,mw55),(14,mw56),(15,mw55),(17,mw55),(18,mw53),(20,mw57),(21,mw55)]
def wb68q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r13.form),(mw56,AlphaZeroCrossRowTable.r14.form),(mw55,AlphaZeroCrossRowTable.r15.form),(mw55,AlphaZeroCrossRowTable.r17.form),(mw53,AlphaZeroCrossRowTable.r18.form),(mw57,AlphaZeroCrossRowTable.r20.form),(mw55,AlphaZeroCrossRowTable.r21.form)]
theorem wb68_scan_active96 : scanOk active96 rows.toList 0 wb68 wb68q = true := by decide +kernel
theorem wb68_valid_active96 : valid rows active96 wb68 = true := (scan_valid_pairs rows active96 wb68 wb68q wb68_scan_active96).1
theorem wb68q_eq : pairs rows wb68 = wb68q := (scan_valid_pairs rows active96 wb68 wb68q wb68_scan_active96).2
theorem wb68_scan_active97 : scanOk active97 rows.toList 0 wb68 wb68q = true := by decide +kernel
theorem wb68_valid_active97 : valid rows active97 wb68 = true := (scan_valid_pairs rows active97 wb68 wb68q wb68_scan_active97).1
theorem wb68_scan_active98 : scanOk active98 rows.toList 0 wb68 wb68q = true := by decide +kernel
theorem wb68_valid_active98 : valid rows active98 wb68 = true := (scan_valid_pairs rows active98 wb68 wb68q wb68_scan_active98).1
theorem wb68_scan_active99 : scanOk active99 rows.toList 0 wb68 wb68q = true := by decide +kernel
theorem wb68_valid_active99 : valid rows active99 wb68 = true := (scan_valid_pairs rows active99 wb68 wb68q wb68_scan_active99).1
def wb69 : Weights := [(32,2)]
def wb69q : List (ℤ × Form) := [(2,AlphaZeroCrossRowTable.r32.form)]
theorem wb69_scan_active96 : scanOk active96 rows.toList 0 wb69 wb69q = true := by decide +kernel
theorem wb69_valid_active96 : valid rows active96 wb69 = true := (scan_valid_pairs rows active96 wb69 wb69q wb69_scan_active96).1
theorem wb69q_eq : pairs rows wb69 = wb69q := (scan_valid_pairs rows active96 wb69 wb69q wb69_scan_active96).2
theorem wb69_scan_active97 : scanOk active97 rows.toList 0 wb69 wb69q = true := by decide +kernel
theorem wb69_valid_active97 : valid rows active97 wb69 = true := (scan_valid_pairs rows active97 wb69 wb69q wb69_scan_active97).1
theorem wb69_scan_active98 : scanOk active98 rows.toList 0 wb69 wb69q = true := by decide +kernel
theorem wb69_valid_active98 : valid rows active98 wb69 = true := (scan_valid_pairs rows active98 wb69 wb69q wb69_scan_active98).1
theorem wb69_scan_active99 : scanOk active99 rows.toList 0 wb69 wb69q = true := by decide +kernel
theorem wb69_valid_active99 : valid rows active99 wb69 = true := (scan_valid_pairs rows active99 wb69 wb69q wb69_scan_active99).1
def wb70 : Weights := [(0,mw48),(1,mw49),(2,mw50),(3,mw23),(5,mw51),(6,mw52),(8,mw58),(10,mw57),(11,mw54)]
def wb70q : List (ℤ × Form) := [(mw48,AlphaZeroCrossRowTable.r0.form),(mw49,AlphaZeroCrossRowTable.r1.form),(mw50,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw51,AlphaZeroCrossRowTable.r5.form),(mw52,AlphaZeroCrossRowTable.r6.form),(mw58,AlphaZeroCrossRowTable.r8.form),(mw57,AlphaZeroCrossRowTable.r10.form),(mw54,AlphaZeroCrossRowTable.r11.form)]
theorem wb70_scan_common : scanOk common rows.toList 0 wb70 wb70q = true := by decide +kernel
theorem wb70_valid_common : valid rows common wb70 = true := (scan_valid_pairs rows common wb70 wb70q wb70_scan_common).1
theorem wb70q_eq : pairs rows wb70 = wb70q := (scan_valid_pairs rows common wb70 wb70q wb70_scan_common).2
def wb71 : Weights := [(13,mw55),(14,mw56),(15,mw55),(17,mw55),(18,mw53),(20,mw57)]
def wb71q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r13.form),(mw56,AlphaZeroCrossRowTable.r14.form),(mw55,AlphaZeroCrossRowTable.r15.form),(mw55,AlphaZeroCrossRowTable.r17.form),(mw53,AlphaZeroCrossRowTable.r18.form),(mw57,AlphaZeroCrossRowTable.r20.form)]
theorem wb71_scan_active100 : scanOk active100 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active100 : valid rows active100 wb71 = true := (scan_valid_pairs rows active100 wb71 wb71q wb71_scan_active100).1
theorem wb71q_eq : pairs rows wb71 = wb71q := (scan_valid_pairs rows active100 wb71 wb71q wb71_scan_active100).2
theorem wb71_scan_active101 : scanOk active101 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active101 : valid rows active101 wb71 = true := (scan_valid_pairs rows active101 wb71 wb71q wb71_scan_active101).1
theorem wb71_scan_active102 : scanOk active102 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active102 : valid rows active102 wb71 = true := (scan_valid_pairs rows active102 wb71 wb71q wb71_scan_active102).1
theorem wb71_scan_active103 : scanOk active103 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active103 : valid rows active103 wb71 = true := (scan_valid_pairs rows active103 wb71 wb71q wb71_scan_active103).1
theorem wb71_scan_active104 : scanOk active104 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active104 : valid rows active104 wb71 = true := (scan_valid_pairs rows active104 wb71 wb71q wb71_scan_active104).1
theorem wb71_scan_active105 : scanOk active105 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active105 : valid rows active105 wb71 = true := (scan_valid_pairs rows active105 wb71 wb71q wb71_scan_active105).1
theorem wb71_scan_active106 : scanOk active106 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active106 : valid rows active106 wb71 = true := (scan_valid_pairs rows active106 wb71 wb71q wb71_scan_active106).1
theorem wb71_scan_active107 : scanOk active107 rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_active107 : valid rows active107 wb71 = true := (scan_valid_pairs rows active107 wb71 wb71q wb71_scan_active107).1
def wb72 : Weights := [(26,mw56),(32,2)]
def wb72q : List (ℤ × Form) := [(mw56,AlphaZeroCrossRowTable.r26.form),(2,AlphaZeroCrossRowTable.r32.form)]
theorem wb72_scan_active100 : scanOk active100 rows.toList 0 wb72 wb72q = true := by decide +kernel
theorem wb72_valid_active100 : valid rows active100 wb72 = true := (scan_valid_pairs rows active100 wb72 wb72q wb72_scan_active100).1
theorem wb72q_eq : pairs rows wb72 = wb72q := (scan_valid_pairs rows active100 wb72 wb72q wb72_scan_active100).2
theorem wb72_scan_active101 : scanOk active101 rows.toList 0 wb72 wb72q = true := by decide +kernel
theorem wb72_valid_active101 : valid rows active101 wb72 = true := (scan_valid_pairs rows active101 wb72 wb72q wb72_scan_active101).1
theorem wb72_scan_active102 : scanOk active102 rows.toList 0 wb72 wb72q = true := by decide +kernel
theorem wb72_valid_active102 : valid rows active102 wb72 = true := (scan_valid_pairs rows active102 wb72 wb72q wb72_scan_active102).1
theorem wb72_scan_active103 : scanOk active103 rows.toList 0 wb72 wb72q = true := by decide +kernel
theorem wb72_valid_active103 : valid rows active103 wb72 = true := (scan_valid_pairs rows active103 wb72 wb72q wb72_scan_active103).1
def wb73 : Weights := [(0,mw48),(1,mw49),(2,mw50),(3,mw23),(5,mw51),(6,mw52),(8,mw53),(9,mw55),(10,mw56),(11,mw54)]
def wb73q : List (ℤ × Form) := [(mw48,AlphaZeroCrossRowTable.r0.form),(mw49,AlphaZeroCrossRowTable.r1.form),(mw50,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw51,AlphaZeroCrossRowTable.r5.form),(mw52,AlphaZeroCrossRowTable.r6.form),(mw53,AlphaZeroCrossRowTable.r8.form),(mw55,AlphaZeroCrossRowTable.r9.form),(mw56,AlphaZeroCrossRowTable.r10.form),(mw54,AlphaZeroCrossRowTable.r11.form)]
theorem wb73_scan_common : scanOk common rows.toList 0 wb73 wb73q = true := by decide +kernel
theorem wb73_valid_common : valid rows common wb73 = true := (scan_valid_pairs rows common wb73 wb73q wb73_scan_common).1
theorem wb73q_eq : pairs rows wb73 = wb73q := (scan_valid_pairs rows common wb73 wb73q wb73_scan_common).2
def wb74 : Weights := [(27,mw55),(32,2)]
def wb74q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r27.form),(2,AlphaZeroCrossRowTable.r32.form)]
theorem wb74_scan_active104 : scanOk active104 rows.toList 0 wb74 wb74q = true := by decide +kernel
theorem wb74_valid_active104 : valid rows active104 wb74 = true := (scan_valid_pairs rows active104 wb74 wb74q wb74_scan_active104).1
theorem wb74q_eq : pairs rows wb74 = wb74q := (scan_valid_pairs rows active104 wb74 wb74q wb74_scan_active104).2
theorem wb74_scan_active105 : scanOk active105 rows.toList 0 wb74 wb74q = true := by decide +kernel
theorem wb74_valid_active105 : valid rows active105 wb74 = true := (scan_valid_pairs rows active105 wb74 wb74q wb74_scan_active105).1
theorem wb74_scan_active106 : scanOk active106 rows.toList 0 wb74 wb74q = true := by decide +kernel
theorem wb74_valid_active106 : valid rows active106 wb74 = true := (scan_valid_pairs rows active106 wb74 wb74q wb74_scan_active106).1
theorem wb74_scan_active107 : scanOk active107 rows.toList 0 wb74 wb74q = true := by decide +kernel
theorem wb74_valid_active107 : valid rows active107 wb74 = true := (scan_valid_pairs rows active107 wb74 wb74q wb74_scan_active107).1
def wb75 : Weights := [(0,mw48),(1,mw49),(2,mw50),(3,mw23),(5,mw51),(6,mw52),(8,mw53),(10,mw59),(11,mw54)]
def wb75q : List (ℤ × Form) := [(mw48,AlphaZeroCrossRowTable.r0.form),(mw49,AlphaZeroCrossRowTable.r1.form),(mw50,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw51,AlphaZeroCrossRowTable.r5.form),(mw52,AlphaZeroCrossRowTable.r6.form),(mw53,AlphaZeroCrossRowTable.r8.form),(mw59,AlphaZeroCrossRowTable.r10.form),(mw54,AlphaZeroCrossRowTable.r11.form)]
theorem wb75_scan_common : scanOk common rows.toList 0 wb75 wb75q = true := by decide +kernel
theorem wb75_valid_common : valid rows common wb75 = true := (scan_valid_pairs rows common wb75 wb75q wb75_scan_common).1
theorem wb75q_eq : pairs rows wb75 = wb75q := (scan_valid_pairs rows common wb75 wb75q wb75_scan_common).2
def wb76 : Weights := [(12,mw55),(13,mw55),(14,mw56),(15,mw55),(17,mw55),(18,mw53),(21,mw55)]
def wb76q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r12.form),(mw55,AlphaZeroCrossRowTable.r13.form),(mw56,AlphaZeroCrossRowTable.r14.form),(mw55,AlphaZeroCrossRowTable.r15.form),(mw55,AlphaZeroCrossRowTable.r17.form),(mw53,AlphaZeroCrossRowTable.r18.form),(mw55,AlphaZeroCrossRowTable.r21.form)]
theorem wb76_scan_active108 : scanOk active108 rows.toList 0 wb76 wb76q = true := by decide +kernel
theorem wb76_valid_active108 : valid rows active108 wb76 = true := (scan_valid_pairs rows active108 wb76 wb76q wb76_scan_active108).1
theorem wb76q_eq : pairs rows wb76 = wb76q := (scan_valid_pairs rows active108 wb76 wb76q wb76_scan_active108).2
theorem wb76_scan_active109 : scanOk active109 rows.toList 0 wb76 wb76q = true := by decide +kernel
theorem wb76_valid_active109 : valid rows active109 wb76 = true := (scan_valid_pairs rows active109 wb76 wb76q wb76_scan_active109).1
theorem wb76_scan_active110 : scanOk active110 rows.toList 0 wb76 wb76q = true := by decide +kernel
theorem wb76_valid_active110 : valid rows active110 wb76 = true := (scan_valid_pairs rows active110 wb76 wb76q wb76_scan_active110).1
theorem wb76_scan_active111 : scanOk active111 rows.toList 0 wb76 wb76q = true := by decide +kernel
theorem wb76_valid_active111 : valid rows active111 wb76 = true := (scan_valid_pairs rows active111 wb76 wb76q wb76_scan_active111).1
def wb77 : Weights := [(28,mw57),(32,2)]
def wb77q : List (ℤ × Form) := [(mw57,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r32.form)]
theorem wb77_scan_active108 : scanOk active108 rows.toList 0 wb77 wb77q = true := by decide +kernel
theorem wb77_valid_active108 : valid rows active108 wb77 = true := (scan_valid_pairs rows active108 wb77 wb77q wb77_scan_active108).1
theorem wb77q_eq : pairs rows wb77 = wb77q := (scan_valid_pairs rows active108 wb77 wb77q wb77_scan_active108).2
theorem wb77_scan_active109 : scanOk active109 rows.toList 0 wb77 wb77q = true := by decide +kernel
theorem wb77_valid_active109 : valid rows active109 wb77 = true := (scan_valid_pairs rows active109 wb77 wb77q wb77_scan_active109).1
theorem wb77_scan_active110 : scanOk active110 rows.toList 0 wb77 wb77q = true := by decide +kernel
theorem wb77_valid_active110 : valid rows active110 wb77 = true := (scan_valid_pairs rows active110 wb77 wb77q wb77_scan_active110).1
theorem wb77_scan_active111 : scanOk active111 rows.toList 0 wb77 wb77q = true := by decide +kernel
theorem wb77_valid_active111 : valid rows active111 wb77 = true := (scan_valid_pairs rows active111 wb77 wb77q wb77_scan_active111).1
def wb78 : Weights := [(0,mw60),(1,mw61),(2,mw62),(3,24913130144),(5,mw63),(6,mw64),(8,123500092230472),(11,602062949623551)]
def wb78q : List (ℤ × Form) := [(mw60,AlphaZeroCrossRowTable.r0.form),(mw61,AlphaZeroCrossRowTable.r1.form),(mw62,AlphaZeroCrossRowTable.r2.form),(24913130144,AlphaZeroCrossRowTable.r3.form),(mw63,AlphaZeroCrossRowTable.r5.form),(mw64,AlphaZeroCrossRowTable.r6.form),(123500092230472,AlphaZeroCrossRowTable.r8.form),(602062949623551,AlphaZeroCrossRowTable.r11.form)]
theorem wb78_scan_common : scanOk common rows.toList 0 wb78 wb78q = true := by decide +kernel
theorem wb78_valid_common : valid rows common wb78 = true := (scan_valid_pairs rows common wb78 wb78q wb78_scan_common).1
theorem wb78q_eq : pairs rows wb78 = wb78q := (scan_valid_pairs rows common wb78 wb78q wb78_scan_common).2
def wb79 : Weights := [(12,mw55),(13,mw57),(14,mw65),(15,mw57),(17,mw57),(18,mw66),(22,mw55)]
def wb79q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r12.form),(mw57,AlphaZeroCrossRowTable.r13.form),(mw65,AlphaZeroCrossRowTable.r14.form),(mw57,AlphaZeroCrossRowTable.r15.form),(mw57,AlphaZeroCrossRowTable.r17.form),(mw66,AlphaZeroCrossRowTable.r18.form),(mw55,AlphaZeroCrossRowTable.r22.form)]
theorem wb79_scan_active112 : scanOk active112 rows.toList 0 wb79 wb79q = true := by decide +kernel
theorem wb79_valid_active112 : valid rows active112 wb79 = true := (scan_valid_pairs rows active112 wb79 wb79q wb79_scan_active112).1
theorem wb79q_eq : pairs rows wb79 = wb79q := (scan_valid_pairs rows active112 wb79 wb79q wb79_scan_active112).2
theorem wb79_scan_active113 : scanOk active113 rows.toList 0 wb79 wb79q = true := by decide +kernel
theorem wb79_valid_active113 : valid rows active113 wb79 = true := (scan_valid_pairs rows active113 wb79 wb79q wb79_scan_active113).1
def wb80 : Weights := [(26,mw65),(28,mw59),(32,4)]
def wb80q : List (ℤ × Form) := [(mw65,AlphaZeroCrossRowTable.r26.form),(mw59,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r32.form)]
theorem wb80_scan_active112 : scanOk active112 rows.toList 0 wb80 wb80q = true := by decide +kernel
theorem wb80_valid_active112 : valid rows active112 wb80 = true := (scan_valid_pairs rows active112 wb80 wb80q wb80_scan_active112).1
theorem wb80q_eq : pairs rows wb80 = wb80q := (scan_valid_pairs rows active112 wb80 wb80q wb80_scan_active112).2
theorem wb80_scan_active113 : scanOk active113 rows.toList 0 wb80 wb80q = true := by decide +kernel
theorem wb80_valid_active113 : valid rows active113 wb80 = true := (scan_valid_pairs rows active113 wb80 wb80q wb80_scan_active113).1
def wb81 : Weights := [(0,mw48),(1,mw49),(2,mw50),(3,mw23),(5,mw51),(6,mw52),(8,mw53),(9,mw55),(10,mw55),(11,mw54)]
def wb81q : List (ℤ × Form) := [(mw48,AlphaZeroCrossRowTable.r0.form),(mw49,AlphaZeroCrossRowTable.r1.form),(mw50,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw51,AlphaZeroCrossRowTable.r5.form),(mw52,AlphaZeroCrossRowTable.r6.form),(mw53,AlphaZeroCrossRowTable.r8.form),(mw55,AlphaZeroCrossRowTable.r9.form),(mw55,AlphaZeroCrossRowTable.r10.form),(mw54,AlphaZeroCrossRowTable.r11.form)]
theorem wb81_scan_common : scanOk common rows.toList 0 wb81 wb81q = true := by decide +kernel
theorem wb81_valid_common : valid rows common wb81 = true := (scan_valid_pairs rows common wb81 wb81q wb81_scan_common).1
theorem wb81q_eq : pairs rows wb81 = wb81q := (scan_valid_pairs rows common wb81 wb81q wb81_scan_common).2
def wb82 : Weights := [(12,mw55),(13,mw55),(14,mw56),(15,mw55),(17,mw55),(18,mw53)]
def wb82q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r12.form),(mw55,AlphaZeroCrossRowTable.r13.form),(mw56,AlphaZeroCrossRowTable.r14.form),(mw55,AlphaZeroCrossRowTable.r15.form),(mw55,AlphaZeroCrossRowTable.r17.form),(mw53,AlphaZeroCrossRowTable.r18.form)]
theorem wb82_scan_common : scanOk common rows.toList 0 wb82 wb82q = true := by decide +kernel
theorem wb82_valid_common : valid rows common wb82 = true := (scan_valid_pairs rows common wb82 wb82q wb82_scan_common).1
theorem wb82q_eq : pairs rows wb82 = wb82q := (scan_valid_pairs rows common wb82 wb82q wb82_scan_common).2
def wb83 : Weights := [(27,mw55),(28,mw57),(32,2)]
def wb83q : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r27.form),(mw57,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r32.form)]
theorem wb83_scan_active116 : scanOk active116 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active116 : valid rows active116 wb83 = true := (scan_valid_pairs rows active116 wb83 wb83q wb83_scan_active116).1
theorem wb83q_eq : pairs rows wb83 = wb83q := (scan_valid_pairs rows active116 wb83 wb83q wb83_scan_active116).2
theorem wb83_scan_active117 : scanOk active117 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active117 : valid rows active117 wb83 = true := (scan_valid_pairs rows active117 wb83 wb83q wb83_scan_active117).1
theorem wb83_scan_active118 : scanOk active118 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active118 : valid rows active118 wb83 = true := (scan_valid_pairs rows active118 wb83 wb83q wb83_scan_active118).1
theorem wb83_scan_active119 : scanOk active119 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active119 : valid rows active119 wb83 = true := (scan_valid_pairs rows active119 wb83 wb83q wb83_scan_active119).1
def wb84 : Weights := [(0,mw67),(1,mw68),(2,mw69),(3,mw70),(5,mw71),(6,mw72),(8,mw73),(10,mw74),(11,mw74)]
def wb84q : List (ℤ × Form) := [(mw67,AlphaZeroCrossRowTable.r0.form),(mw68,AlphaZeroCrossRowTable.r1.form),(mw69,AlphaZeroCrossRowTable.r2.form),(mw70,AlphaZeroCrossRowTable.r3.form),(mw71,AlphaZeroCrossRowTable.r5.form),(mw72,AlphaZeroCrossRowTable.r6.form),(mw73,AlphaZeroCrossRowTable.r8.form),(mw74,AlphaZeroCrossRowTable.r10.form),(mw74,AlphaZeroCrossRowTable.r11.form)]
theorem wb84_scan_common : scanOk common rows.toList 0 wb84 wb84q = true := by decide +kernel
theorem wb84_valid_common : valid rows common wb84 = true := (scan_valid_pairs rows common wb84 wb84q wb84_scan_common).1
theorem wb84q_eq : pairs rows wb84 = wb84q := (scan_valid_pairs rows common wb84 wb84q wb84_scan_common).2
def wb85 : Weights := [(13,mw75),(14,mw76),(15,mw75),(17,mw75),(18,mw73),(20,mw77),(21,mw75)]
def wb85q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r13.form),(mw76,AlphaZeroCrossRowTable.r14.form),(mw75,AlphaZeroCrossRowTable.r15.form),(mw75,AlphaZeroCrossRowTable.r17.form),(mw73,AlphaZeroCrossRowTable.r18.form),(mw77,AlphaZeroCrossRowTable.r20.form),(mw75,AlphaZeroCrossRowTable.r21.form)]
theorem wb85_scan_active120 : scanOk active120 rows.toList 0 wb85 wb85q = true := by decide +kernel
theorem wb85_valid_active120 : valid rows active120 wb85 = true := (scan_valid_pairs rows active120 wb85 wb85q wb85_scan_active120).1
theorem wb85q_eq : pairs rows wb85 = wb85q := (scan_valid_pairs rows active120 wb85 wb85q wb85_scan_active120).2
theorem wb85_scan_active121 : scanOk active121 rows.toList 0 wb85 wb85q = true := by decide +kernel
theorem wb85_valid_active121 : valid rows active121 wb85 = true := (scan_valid_pairs rows active121 wb85 wb85q wb85_scan_active121).1
theorem wb85_scan_active122 : scanOk active122 rows.toList 0 wb85 wb85q = true := by decide +kernel
theorem wb85_valid_active122 : valid rows active122 wb85 = true := (scan_valid_pairs rows active122 wb85 wb85q wb85_scan_active122).1
theorem wb85_scan_active123 : scanOk active123 rows.toList 0 wb85 wb85q = true := by decide +kernel
theorem wb85_valid_active123 : valid rows active123 wb85 = true := (scan_valid_pairs rows active123 wb85 wb85q wb85_scan_active123).1
def wb86 : Weights := [(33,2)]
def wb86q : List (ℤ × Form) := [(2,AlphaZeroCrossRowTable.r33.form)]
theorem wb86_scan_active120 : scanOk active120 rows.toList 0 wb86 wb86q = true := by decide +kernel
theorem wb86_valid_active120 : valid rows active120 wb86 = true := (scan_valid_pairs rows active120 wb86 wb86q wb86_scan_active120).1
theorem wb86q_eq : pairs rows wb86 = wb86q := (scan_valid_pairs rows active120 wb86 wb86q wb86_scan_active120).2
theorem wb86_scan_active121 : scanOk active121 rows.toList 0 wb86 wb86q = true := by decide +kernel
theorem wb86_valid_active121 : valid rows active121 wb86 = true := (scan_valid_pairs rows active121 wb86 wb86q wb86_scan_active121).1
theorem wb86_scan_active122 : scanOk active122 rows.toList 0 wb86 wb86q = true := by decide +kernel
theorem wb86_valid_active122 : valid rows active122 wb86 = true := (scan_valid_pairs rows active122 wb86 wb86q wb86_scan_active122).1
theorem wb86_scan_active123 : scanOk active123 rows.toList 0 wb86 wb86q = true := by decide +kernel
theorem wb86_valid_active123 : valid rows active123 wb86 = true := (scan_valid_pairs rows active123 wb86 wb86q wb86_scan_active123).1
def wb87 : Weights := [(0,mw67),(1,mw68),(2,mw69),(3,mw70),(5,mw71),(6,mw72),(8,mw78),(10,mw77),(11,mw74)]
def wb87q : List (ℤ × Form) := [(mw67,AlphaZeroCrossRowTable.r0.form),(mw68,AlphaZeroCrossRowTable.r1.form),(mw69,AlphaZeroCrossRowTable.r2.form),(mw70,AlphaZeroCrossRowTable.r3.form),(mw71,AlphaZeroCrossRowTable.r5.form),(mw72,AlphaZeroCrossRowTable.r6.form),(mw78,AlphaZeroCrossRowTable.r8.form),(mw77,AlphaZeroCrossRowTable.r10.form),(mw74,AlphaZeroCrossRowTable.r11.form)]
theorem wb87_scan_common : scanOk common rows.toList 0 wb87 wb87q = true := by decide +kernel
theorem wb87_valid_common : valid rows common wb87 = true := (scan_valid_pairs rows common wb87 wb87q wb87_scan_common).1
theorem wb87q_eq : pairs rows wb87 = wb87q := (scan_valid_pairs rows common wb87 wb87q wb87_scan_common).2
def wb88 : Weights := [(13,mw75),(14,mw76),(15,mw75),(17,mw75),(18,mw73),(20,mw77)]
def wb88q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r13.form),(mw76,AlphaZeroCrossRowTable.r14.form),(mw75,AlphaZeroCrossRowTable.r15.form),(mw75,AlphaZeroCrossRowTable.r17.form),(mw73,AlphaZeroCrossRowTable.r18.form),(mw77,AlphaZeroCrossRowTable.r20.form)]
theorem wb88_scan_active124 : scanOk active124 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active124 : valid rows active124 wb88 = true := (scan_valid_pairs rows active124 wb88 wb88q wb88_scan_active124).1
theorem wb88q_eq : pairs rows wb88 = wb88q := (scan_valid_pairs rows active124 wb88 wb88q wb88_scan_active124).2
theorem wb88_scan_active125 : scanOk active125 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active125 : valid rows active125 wb88 = true := (scan_valid_pairs rows active125 wb88 wb88q wb88_scan_active125).1
theorem wb88_scan_active126 : scanOk active126 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active126 : valid rows active126 wb88 = true := (scan_valid_pairs rows active126 wb88 wb88q wb88_scan_active126).1
theorem wb88_scan_active127 : scanOk active127 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active127 : valid rows active127 wb88 = true := (scan_valid_pairs rows active127 wb88 wb88q wb88_scan_active127).1
theorem wb88_scan_active128 : scanOk active128 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active128 : valid rows active128 wb88 = true := (scan_valid_pairs rows active128 wb88 wb88q wb88_scan_active128).1
theorem wb88_scan_active129 : scanOk active129 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active129 : valid rows active129 wb88 = true := (scan_valid_pairs rows active129 wb88 wb88q wb88_scan_active129).1
theorem wb88_scan_active130 : scanOk active130 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active130 : valid rows active130 wb88 = true := (scan_valid_pairs rows active130 wb88 wb88q wb88_scan_active130).1
theorem wb88_scan_active131 : scanOk active131 rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_active131 : valid rows active131 wb88 = true := (scan_valid_pairs rows active131 wb88 wb88q wb88_scan_active131).1
def wb89 : Weights := [(26,mw76),(33,2)]
def wb89q : List (ℤ × Form) := [(mw76,AlphaZeroCrossRowTable.r26.form),(2,AlphaZeroCrossRowTable.r33.form)]
theorem wb89_scan_active124 : scanOk active124 rows.toList 0 wb89 wb89q = true := by decide +kernel
theorem wb89_valid_active124 : valid rows active124 wb89 = true := (scan_valid_pairs rows active124 wb89 wb89q wb89_scan_active124).1
theorem wb89q_eq : pairs rows wb89 = wb89q := (scan_valid_pairs rows active124 wb89 wb89q wb89_scan_active124).2
theorem wb89_scan_active125 : scanOk active125 rows.toList 0 wb89 wb89q = true := by decide +kernel
theorem wb89_valid_active125 : valid rows active125 wb89 = true := (scan_valid_pairs rows active125 wb89 wb89q wb89_scan_active125).1
theorem wb89_scan_active126 : scanOk active126 rows.toList 0 wb89 wb89q = true := by decide +kernel
theorem wb89_valid_active126 : valid rows active126 wb89 = true := (scan_valid_pairs rows active126 wb89 wb89q wb89_scan_active126).1
theorem wb89_scan_active127 : scanOk active127 rows.toList 0 wb89 wb89q = true := by decide +kernel
theorem wb89_valid_active127 : valid rows active127 wb89 = true := (scan_valid_pairs rows active127 wb89 wb89q wb89_scan_active127).1
def wb90 : Weights := [(0,mw67),(1,mw68),(2,mw69),(3,mw70),(5,mw71),(6,mw72),(8,mw73),(9,mw75),(10,mw76),(11,mw74)]
def wb90q : List (ℤ × Form) := [(mw67,AlphaZeroCrossRowTable.r0.form),(mw68,AlphaZeroCrossRowTable.r1.form),(mw69,AlphaZeroCrossRowTable.r2.form),(mw70,AlphaZeroCrossRowTable.r3.form),(mw71,AlphaZeroCrossRowTable.r5.form),(mw72,AlphaZeroCrossRowTable.r6.form),(mw73,AlphaZeroCrossRowTable.r8.form),(mw75,AlphaZeroCrossRowTable.r9.form),(mw76,AlphaZeroCrossRowTable.r10.form),(mw74,AlphaZeroCrossRowTable.r11.form)]
theorem wb90_scan_common : scanOk common rows.toList 0 wb90 wb90q = true := by decide +kernel
theorem wb90_valid_common : valid rows common wb90 = true := (scan_valid_pairs rows common wb90 wb90q wb90_scan_common).1
theorem wb90q_eq : pairs rows wb90 = wb90q := (scan_valid_pairs rows common wb90 wb90q wb90_scan_common).2
def wb91 : Weights := [(27,mw75),(33,2)]
def wb91q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r27.form),(2,AlphaZeroCrossRowTable.r33.form)]
theorem wb91_scan_active128 : scanOk active128 rows.toList 0 wb91 wb91q = true := by decide +kernel
theorem wb91_valid_active128 : valid rows active128 wb91 = true := (scan_valid_pairs rows active128 wb91 wb91q wb91_scan_active128).1
theorem wb91q_eq : pairs rows wb91 = wb91q := (scan_valid_pairs rows active128 wb91 wb91q wb91_scan_active128).2
theorem wb91_scan_active129 : scanOk active129 rows.toList 0 wb91 wb91q = true := by decide +kernel
theorem wb91_valid_active129 : valid rows active129 wb91 = true := (scan_valid_pairs rows active129 wb91 wb91q wb91_scan_active129).1
theorem wb91_scan_active130 : scanOk active130 rows.toList 0 wb91 wb91q = true := by decide +kernel
theorem wb91_valid_active130 : valid rows active130 wb91 = true := (scan_valid_pairs rows active130 wb91 wb91q wb91_scan_active130).1
theorem wb91_scan_active131 : scanOk active131 rows.toList 0 wb91 wb91q = true := by decide +kernel
theorem wb91_valid_active131 : valid rows active131 wb91 = true := (scan_valid_pairs rows active131 wb91 wb91q wb91_scan_active131).1
def wb92 : Weights := [(0,mw67),(1,mw68),(2,mw69),(3,mw70),(5,mw71),(6,mw72),(8,mw73),(10,mw79),(11,mw74)]
def wb92q : List (ℤ × Form) := [(mw67,AlphaZeroCrossRowTable.r0.form),(mw68,AlphaZeroCrossRowTable.r1.form),(mw69,AlphaZeroCrossRowTable.r2.form),(mw70,AlphaZeroCrossRowTable.r3.form),(mw71,AlphaZeroCrossRowTable.r5.form),(mw72,AlphaZeroCrossRowTable.r6.form),(mw73,AlphaZeroCrossRowTable.r8.form),(mw79,AlphaZeroCrossRowTable.r10.form),(mw74,AlphaZeroCrossRowTable.r11.form)]
theorem wb92_scan_common : scanOk common rows.toList 0 wb92 wb92q = true := by decide +kernel
theorem wb92_valid_common : valid rows common wb92 = true := (scan_valid_pairs rows common wb92 wb92q wb92_scan_common).1
theorem wb92q_eq : pairs rows wb92 = wb92q := (scan_valid_pairs rows common wb92 wb92q wb92_scan_common).2
def wb93 : Weights := [(12,mw75),(13,mw75),(14,mw76),(15,mw75),(17,mw75),(18,mw73),(21,mw75)]
def wb93q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r12.form),(mw75,AlphaZeroCrossRowTable.r13.form),(mw76,AlphaZeroCrossRowTable.r14.form),(mw75,AlphaZeroCrossRowTable.r15.form),(mw75,AlphaZeroCrossRowTable.r17.form),(mw73,AlphaZeroCrossRowTable.r18.form),(mw75,AlphaZeroCrossRowTable.r21.form)]
theorem wb93_scan_active132 : scanOk active132 rows.toList 0 wb93 wb93q = true := by decide +kernel
theorem wb93_valid_active132 : valid rows active132 wb93 = true := (scan_valid_pairs rows active132 wb93 wb93q wb93_scan_active132).1
theorem wb93q_eq : pairs rows wb93 = wb93q := (scan_valid_pairs rows active132 wb93 wb93q wb93_scan_active132).2
theorem wb93_scan_active133 : scanOk active133 rows.toList 0 wb93 wb93q = true := by decide +kernel
theorem wb93_valid_active133 : valid rows active133 wb93 = true := (scan_valid_pairs rows active133 wb93 wb93q wb93_scan_active133).1
theorem wb93_scan_active134 : scanOk active134 rows.toList 0 wb93 wb93q = true := by decide +kernel
theorem wb93_valid_active134 : valid rows active134 wb93 = true := (scan_valid_pairs rows active134 wb93 wb93q wb93_scan_active134).1
theorem wb93_scan_active135 : scanOk active135 rows.toList 0 wb93 wb93q = true := by decide +kernel
theorem wb93_valid_active135 : valid rows active135 wb93 = true := (scan_valid_pairs rows active135 wb93 wb93q wb93_scan_active135).1
def wb94 : Weights := [(28,mw77),(33,2)]
def wb94q : List (ℤ × Form) := [(mw77,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r33.form)]
theorem wb94_scan_active132 : scanOk active132 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active132 : valid rows active132 wb94 = true := (scan_valid_pairs rows active132 wb94 wb94q wb94_scan_active132).1
theorem wb94q_eq : pairs rows wb94 = wb94q := (scan_valid_pairs rows active132 wb94 wb94q wb94_scan_active132).2
theorem wb94_scan_active133 : scanOk active133 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active133 : valid rows active133 wb94 = true := (scan_valid_pairs rows active133 wb94 wb94q wb94_scan_active133).1
theorem wb94_scan_active134 : scanOk active134 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active134 : valid rows active134 wb94 = true := (scan_valid_pairs rows active134 wb94 wb94q wb94_scan_active134).1
theorem wb94_scan_active135 : scanOk active135 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active135 : valid rows active135 wb94 = true := (scan_valid_pairs rows active135 wb94 wb94q wb94_scan_active135).1
def wb95 : Weights := [(0,mw80),(1,mw81),(2,mw82),(3,51665383136),(5,mw83),(6,mw84),(8,123499932503416),(11,602062170954153)]
def wb95q : List (ℤ × Form) := [(mw80,AlphaZeroCrossRowTable.r0.form),(mw81,AlphaZeroCrossRowTable.r1.form),(mw82,AlphaZeroCrossRowTable.r2.form),(51665383136,AlphaZeroCrossRowTable.r3.form),(mw83,AlphaZeroCrossRowTable.r5.form),(mw84,AlphaZeroCrossRowTable.r6.form),(123499932503416,AlphaZeroCrossRowTable.r8.form),(602062170954153,AlphaZeroCrossRowTable.r11.form)]
theorem wb95_scan_common : scanOk common rows.toList 0 wb95 wb95q = true := by decide +kernel
theorem wb95_valid_common : valid rows common wb95 = true := (scan_valid_pairs rows common wb95 wb95q wb95_scan_common).1
theorem wb95q_eq : pairs rows wb95 = wb95q := (scan_valid_pairs rows common wb95 wb95q wb95_scan_common).2
def wb96 : Weights := [(12,mw75),(13,mw77),(14,mw85),(15,mw77),(17,mw77),(18,mw86),(22,mw75)]
def wb96q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r12.form),(mw77,AlphaZeroCrossRowTable.r13.form),(mw85,AlphaZeroCrossRowTable.r14.form),(mw77,AlphaZeroCrossRowTable.r15.form),(mw77,AlphaZeroCrossRowTable.r17.form),(mw86,AlphaZeroCrossRowTable.r18.form),(mw75,AlphaZeroCrossRowTable.r22.form)]
theorem wb96_scan_active136 : scanOk active136 rows.toList 0 wb96 wb96q = true := by decide +kernel
theorem wb96_valid_active136 : valid rows active136 wb96 = true := (scan_valid_pairs rows active136 wb96 wb96q wb96_scan_active136).1
theorem wb96q_eq : pairs rows wb96 = wb96q := (scan_valid_pairs rows active136 wb96 wb96q wb96_scan_active136).2
theorem wb96_scan_active137 : scanOk active137 rows.toList 0 wb96 wb96q = true := by decide +kernel
theorem wb96_valid_active137 : valid rows active137 wb96 = true := (scan_valid_pairs rows active137 wb96 wb96q wb96_scan_active137).1
def wb97 : Weights := [(26,mw85),(28,mw79),(33,4)]
def wb97q : List (ℤ × Form) := [(mw85,AlphaZeroCrossRowTable.r26.form),(mw79,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r33.form)]
theorem wb97_scan_active136 : scanOk active136 rows.toList 0 wb97 wb97q = true := by decide +kernel
theorem wb97_valid_active136 : valid rows active136 wb97 = true := (scan_valid_pairs rows active136 wb97 wb97q wb97_scan_active136).1
theorem wb97q_eq : pairs rows wb97 = wb97q := (scan_valid_pairs rows active136 wb97 wb97q wb97_scan_active136).2
theorem wb97_scan_active137 : scanOk active137 rows.toList 0 wb97 wb97q = true := by decide +kernel
theorem wb97_valid_active137 : valid rows active137 wb97 = true := (scan_valid_pairs rows active137 wb97 wb97q wb97_scan_active137).1
def wb98 : Weights := [(0,mw67),(1,mw68),(2,mw69),(3,mw70),(5,mw71),(6,mw72),(8,mw73),(9,mw75),(10,mw75),(11,mw74)]
def wb98q : List (ℤ × Form) := [(mw67,AlphaZeroCrossRowTable.r0.form),(mw68,AlphaZeroCrossRowTable.r1.form),(mw69,AlphaZeroCrossRowTable.r2.form),(mw70,AlphaZeroCrossRowTable.r3.form),(mw71,AlphaZeroCrossRowTable.r5.form),(mw72,AlphaZeroCrossRowTable.r6.form),(mw73,AlphaZeroCrossRowTable.r8.form),(mw75,AlphaZeroCrossRowTable.r9.form),(mw75,AlphaZeroCrossRowTable.r10.form),(mw74,AlphaZeroCrossRowTable.r11.form)]
theorem wb98_scan_common : scanOk common rows.toList 0 wb98 wb98q = true := by decide +kernel
theorem wb98_valid_common : valid rows common wb98 = true := (scan_valid_pairs rows common wb98 wb98q wb98_scan_common).1
theorem wb98q_eq : pairs rows wb98 = wb98q := (scan_valid_pairs rows common wb98 wb98q wb98_scan_common).2
def wb99 : Weights := [(12,mw75),(13,mw75),(14,mw76),(15,mw75),(17,mw75),(18,mw73)]
def wb99q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r12.form),(mw75,AlphaZeroCrossRowTable.r13.form),(mw76,AlphaZeroCrossRowTable.r14.form),(mw75,AlphaZeroCrossRowTable.r15.form),(mw75,AlphaZeroCrossRowTable.r17.form),(mw73,AlphaZeroCrossRowTable.r18.form)]
theorem wb99_scan_common : scanOk common rows.toList 0 wb99 wb99q = true := by decide +kernel
theorem wb99_valid_common : valid rows common wb99 = true := (scan_valid_pairs rows common wb99 wb99q wb99_scan_common).1
theorem wb99q_eq : pairs rows wb99 = wb99q := (scan_valid_pairs rows common wb99 wb99q wb99_scan_common).2
def wb100 : Weights := [(27,mw75),(28,mw77),(33,2)]
def wb100q : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r27.form),(mw77,AlphaZeroCrossRowTable.r28.form),(2,AlphaZeroCrossRowTable.r33.form)]
theorem wb100_scan_active140 : scanOk active140 rows.toList 0 wb100 wb100q = true := by decide +kernel
theorem wb100_valid_active140 : valid rows active140 wb100 = true := (scan_valid_pairs rows active140 wb100 wb100q wb100_scan_active140).1
theorem wb100q_eq : pairs rows wb100 = wb100q := (scan_valid_pairs rows active140 wb100 wb100q wb100_scan_active140).2
theorem wb100_scan_active141 : scanOk active141 rows.toList 0 wb100 wb100q = true := by decide +kernel
theorem wb100_valid_active141 : valid rows active141 wb100 = true := (scan_valid_pairs rows active141 wb100 wb100q wb100_scan_active141).1
theorem wb100_scan_active142 : scanOk active142 rows.toList 0 wb100 wb100q = true := by decide +kernel
theorem wb100_valid_active142 : valid rows active142 wb100 = true := (scan_valid_pairs rows active142 wb100 wb100q wb100_scan_active142).1
theorem wb100_scan_active143 : scanOk active143 rows.toList 0 wb100 wb100q = true := by decide +kernel
theorem wb100_valid_active143 : valid rows active143 wb100 = true := (scan_valid_pairs rows active143 wb100 wb100q wb100_scan_active143).1
namespace case0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active0⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active2⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active3 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 (wb0 ++ (wb1))
    (wb0q ++ (wb1q))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, wb1_valid_active3⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq])
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 (wb2 ++ (wb3 ++ (wb4)))
    (wb2q ++ (wb3q ++ (wb4q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active4, wb4_valid_active4⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq, wb4q_eq])
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active5 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 (wb2 ++ (wb3 ++ (wb4)))
    (wb2q ++ (wb3q ++ (wb4q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active5, wb4_valid_active5⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq, wb4q_eq])
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 (wb2 ++ (wb3 ++ (wb4)))
    (wb2q ++ (wb3q ++ (wb4q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active6, wb4_valid_active6⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq, wb4q_eq])
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active7 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 (wb2 ++ (wb3 ++ (wb4)))
    (wb2q ++ (wb3q ++ (wb4q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb2 wb2_valid_common, wb3_valid_active7, wb4_valid_active7⟩)
    (by simp only [pairs_append, wb2q_eq, wb3q_eq, wb4q_eq])
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active8 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 (wb5 ++ (wb3 ++ (wb6)))
    (wb5q ++ (wb3q ++ (wb6q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb5 wb5_valid_common, wb3_valid_active8, wb6_valid_active8⟩)
    (by simp only [pairs_append, wb5q_eq, wb3q_eq, wb6q_eq])
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active9 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 (wb5 ++ (wb3 ++ (wb6)))
    (wb5q ++ (wb3q ++ (wb6q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb5 wb5_valid_common, wb3_valid_active9, wb6_valid_active9⟩)
    (by simp only [pairs_append, wb5q_eq, wb3q_eq, wb6q_eq])
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active10 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 (wb5 ++ (wb3 ++ (wb6)))
    (wb5q ++ (wb3q ++ (wb6q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb5 wb5_valid_common, wb3_valid_active10, wb6_valid_active10⟩)
    (by simp only [pairs_append, wb5q_eq, wb3q_eq, wb6q_eq])
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active11 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 (wb5 ++ (wb3 ++ (wb6)))
    (wb5q ++ (wb3q ++ (wb6q)))
    4807224718 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb5 wb5_valid_common, wb3_valid_active11, wb6_valid_active11⟩)
    (by simp only [pairs_append, wb5q_eq, wb3q_eq, wb6q_eq])
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active12 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 (wb7 ++ (wb8 ++ (wb9)))
    (wb7q ++ (wb8q ++ (wb9q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active12, wb9_valid_active12⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active13 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 (wb7 ++ (wb8 ++ (wb9)))
    (wb7q ++ (wb8q ++ (wb9q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active13, wb9_valid_active13⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active14 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 (wb7 ++ (wb8 ++ (wb9)))
    (wb7q ++ (wb8q ++ (wb9q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active14, wb9_valid_active14⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active15 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 (wb7 ++ (wb8 ++ (wb9)))
    (wb7q ++ (wb8q ++ (wb9q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb7 wb7_valid_common, wb8_valid_active15, wb9_valid_active15⟩)
    (by simp only [pairs_append, wb7q_eq, wb8q_eq, wb9q_eq])
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active16 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 (wb10 ++ (wb11 ++ (wb12)))
    (wb10q ++ (wb11q ++ (wb12q)))
    9614448794 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active16, wb12_valid_active16⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq, wb12q_eq])
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active17 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 (wb10 ++ (wb11 ++ (wb12)))
    (wb10q ++ (wb11q ++ (wb12q)))
    9614448794 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb10 wb10_valid_common, wb11_valid_active17, wb12_valid_active17⟩)
    (by simp only [pairs_append, wb10q_eq, wb11q_eq, wb12q_eq])
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,65968),(4,6848),(6,-6848),(7,9844),(8,214),(11,3852)]
private def b0wq : List (ℤ × Form) := [(65968,AlphaZeroCrossRowTable.r2.form),(6848,AlphaZeroCrossRowTable.r4.form),(-6848,AlphaZeroCrossRowTable.r6.form),(9844,AlphaZeroCrossRowTable.r7.form),(214,AlphaZeroCrossRowTable.r8.form),(3852,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active18 : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active18 : valid rows active18 b0w = true := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active18 b0w b0wq b0w_scan_active18).2
private def b1w : Weights := [(12,642),(13,2568),(16,-1284),(17,mw3),(18,214),(19,32),(23,642)]
private def b1wq : List (ℤ × Form) := [(642,AlphaZeroCrossRowTable.r12.form),(2568,AlphaZeroCrossRowTable.r13.form),(-1284,AlphaZeroCrossRowTable.r16.form),(mw3,AlphaZeroCrossRowTable.r17.form),(214,AlphaZeroCrossRowTable.r18.form),(32,AlphaZeroCrossRowTable.r19.form),(642,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active18 : scanOk active18 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active18 : valid rows active18 b1w = true := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active18 b1w b1wq b1w_scan_active18).2
private def b2w : Weights := [(25,321),(28,2247)]
private def b2wq : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r25.form),(2247,AlphaZeroCrossRowTable.r28.form)]
private theorem b2w_scan_active18 : scanOk active18 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active18 : valid rows active18 b2w = true := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active18 b2w b2wq b2w_scan_active18).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    9614449436 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active18, b1w_valid_active18, b2w_valid_active18⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,65968),(4,6848),(6,-6848),(7,9844),(8,856),(11,3852)]
private def b0wq : List (ℤ × Form) := [(65968,AlphaZeroCrossRowTable.r2.form),(6848,AlphaZeroCrossRowTable.r4.form),(-6848,AlphaZeroCrossRowTable.r6.form),(9844,AlphaZeroCrossRowTable.r7.form),(856,AlphaZeroCrossRowTable.r8.form),(3852,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active19 : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active19 : valid rows active19 b0w = true := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active19 b0w b0wq b0w_scan_active19).2
private def b1w : Weights := [(12,321),(13,2568),(16,-1284),(17,mw3),(18,214),(19,32)]
private def b1wq : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r12.form),(2568,AlphaZeroCrossRowTable.r13.form),(-1284,AlphaZeroCrossRowTable.r16.form),(mw3,AlphaZeroCrossRowTable.r17.form),(214,AlphaZeroCrossRowTable.r18.form),(32,AlphaZeroCrossRowTable.r19.form)]
private theorem b1w_scan_active19 : scanOk active19 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active19 : valid rows active19 b1w = true := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active19 b1w b1wq b1w_scan_active19).2
private def b2w : Weights := [(24,321),(25,321),(28,2247)]
private def b2wq : List (ℤ × Form) := [(321,AlphaZeroCrossRowTable.r24.form),(321,AlphaZeroCrossRowTable.r25.form),(2247,AlphaZeroCrossRowTable.r28.form)]
private theorem b2w_scan_active19 : scanOk active19 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active19 : valid rows active19 b2w = true := (scan_valid_pairs rows active19 b2w b2wq b2w_scan_active19).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active19 b2w b2wq b2w_scan_active19).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    9614449436 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active19, b1w_valid_active19, b2w_valid_active19⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active20 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 (wb13 ++ (wb14 ++ (wb15)))
    (wb13q ++ (wb14q ++ (wb15q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb13 wb13_valid_common, wb14_valid_active20, wb15_valid_active20⟩)
    (by simp only [pairs_append, wb13q_eq, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active21 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 (wb13 ++ (wb14 ++ (wb15)))
    (wb13q ++ (wb14q ++ (wb15q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb13 wb13_valid_common, wb14_valid_active21, wb15_valid_active21⟩)
    (by simp only [pairs_append, wb13q_eq, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active22 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 (wb13 ++ (wb14 ++ (wb15)))
    (wb13q ++ (wb14q ++ (wb15q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb13 wb13_valid_common, wb14_valid_active22, wb15_valid_active22⟩)
    (by simp only [pairs_append, wb13q_eq, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active23 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 (wb13 ++ (wb14 ++ (wb15)))
    (wb13q ++ (wb14q ++ (wb15q)))
    4807224397 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb13 wb13_valid_common, wb14_valid_active23, wb15_valid_active23⟩)
    (by simp only [pairs_append, wb13q_eq, wb14q_eq, wb15q_eq])
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active24 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active24, wb18_valid_active24⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active25 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active25, wb18_valid_active25⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active26 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active26, wb18_valid_active26⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active27 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 (wb16 ++ (wb17 ++ (wb18)))
    (wb16q ++ (wb17q ++ (wb18q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb16 wb16_valid_common, wb17_valid_active27, wb18_valid_active27⟩)
    (by simp only [pairs_append, wb16q_eq, wb17q_eq, wb18q_eq])
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active28 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active28, wb21_valid_active28⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active29 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active29, wb21_valid_active29⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active30 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active30, wb21_valid_active30⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active31 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 (wb19 ++ (wb20 ++ (wb21)))
    (wb19q ++ (wb20q ++ (wb21q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb19 wb19_valid_common, wb20_valid_active31, wb21_valid_active31⟩)
    (by simp only [pairs_append, wb19q_eq, wb20q_eq, wb21q_eq])
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active32 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 (wb22 ++ (wb20 ++ (wb23)))
    (wb22q ++ (wb20q ++ (wb23q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb20_valid_active32, wb23_valid_active32⟩)
    (by simp only [pairs_append, wb22q_eq, wb20q_eq, wb23q_eq])
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active33 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 (wb22 ++ (wb20 ++ (wb23)))
    (wb22q ++ (wb20q ++ (wb23q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb20_valid_active33, wb23_valid_active33⟩)
    (by simp only [pairs_append, wb22q_eq, wb20q_eq, wb23q_eq])
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active34 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 (wb22 ++ (wb20 ++ (wb23)))
    (wb22q ++ (wb20q ++ (wb23q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb20_valid_active34, wb23_valid_active34⟩)
    (by simp only [pairs_append, wb22q_eq, wb20q_eq, wb23q_eq])
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active35 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 (wb22 ++ (wb20 ++ (wb23)))
    (wb22q ++ (wb20q ++ (wb23q)))
    2403827458 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb22 wb22_valid_common, wb20_valid_active35, wb23_valid_active35⟩)
    (by simp only [pairs_append, wb22q_eq, wb20q_eq, wb23q_eq])
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active36 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 (wb24 ++ (wb25 ++ (wb26)))
    (wb24q ++ (wb25q ++ (wb26q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb24 wb24_valid_common, wb25_valid_active36, wb26_valid_active36⟩)
    (by simp only [pairs_append, wb24q_eq, wb25q_eq, wb26q_eq])
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active37 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 (wb24 ++ (wb25 ++ (wb26)))
    (wb24q ++ (wb25q ++ (wb26q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb24 wb24_valid_common, wb25_valid_active37, wb26_valid_active37⟩)
    (by simp only [pairs_append, wb24q_eq, wb25q_eq, wb26q_eq])
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active38 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 (wb24 ++ (wb25 ++ (wb26)))
    (wb24q ++ (wb25q ++ (wb26q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb24 wb24_valid_common, wb25_valid_active38, wb26_valid_active38⟩)
    (by simp only [pairs_append, wb24q_eq, wb25q_eq, wb26q_eq])
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active39 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 (wb24 ++ (wb25 ++ (wb26)))
    (wb24q ++ (wb25q ++ (wb26q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb24 wb24_valid_common, wb25_valid_active39, wb26_valid_active39⟩)
    (by simp only [pairs_append, wb24q_eq, wb25q_eq, wb26q_eq])
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active40 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 (wb27 ++ (wb28 ++ (wb29)))
    (wb27q ++ (wb28q ++ (wb29q)))
    4807654598 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb27 wb27_valid_common, wb28_valid_active40, wb29_valid_active40⟩)
    (by simp only [pairs_append, wb27q_eq, wb28q_eq, wb29q_eq])
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active41 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 (wb27 ++ (wb28 ++ (wb29)))
    (wb27q ++ (wb28q ++ (wb29q)))
    4807654598 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb27 wb27_valid_common, wb28_valid_active41, wb29_valid_active41⟩)
    (by simp only [pairs_append, wb27q_eq, wb28q_eq, wb29q_eq])
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(2,32912),(4,mw1),(5,16),(6,mw2),(7,4892),(8,106),(11,1908)]
private def b0wq : List (ℤ × Form) := [(32912,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4892,AlphaZeroCrossRowTable.r7.form),(106,AlphaZeroCrossRowTable.r8.form),(1908,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active42 : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active42 : valid rows active42 b0w = true := (scan_valid_pairs rows active42 b0w b0wq b0w_scan_active42).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active42 b0w b0wq b0w_scan_active42).2
private def b1w : Weights := [(12,318),(13,1272),(16,-636),(17,954),(18,106),(23,318)]
private def b1wq : List (ℤ × Form) := [(318,AlphaZeroCrossRowTable.r12.form),(1272,AlphaZeroCrossRowTable.r13.form),(-636,AlphaZeroCrossRowTable.r16.form),(954,AlphaZeroCrossRowTable.r17.form),(106,AlphaZeroCrossRowTable.r18.form),(318,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active42 : scanOk active42 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active42 : valid rows active42 b1w = true := (scan_valid_pairs rows active42 b1w b1wq b1w_scan_active42).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active42 b1w b1wq b1w_scan_active42).2
private def b2w : Weights := [(25,159),(28,1113),(29,16)]
private def b2wq : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r25.form),(1113,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b2w_scan_active42 : scanOk active42 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active42 : valid rows active42 b2w = true := (scan_valid_pairs rows active42 b2w b2wq b2w_scan_active42).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active42 b2w b2wq b2w_scan_active42).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    4807654916 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active42, b1w_valid_active42, b2w_valid_active42⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(2,32912),(4,mw1),(5,16),(6,mw2),(7,4892),(8,424),(11,1908)]
private def b0wq : List (ℤ × Form) := [(32912,AlphaZeroCrossRowTable.r2.form),(mw1,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(mw2,AlphaZeroCrossRowTable.r6.form),(4892,AlphaZeroCrossRowTable.r7.form),(424,AlphaZeroCrossRowTable.r8.form),(1908,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active43 : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active43 : valid rows active43 b0w = true := (scan_valid_pairs rows active43 b0w b0wq b0w_scan_active43).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active43 b0w b0wq b0w_scan_active43).2
private def b1w : Weights := [(12,159),(13,1272),(16,-636),(17,954),(18,106)]
private def b1wq : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r12.form),(1272,AlphaZeroCrossRowTable.r13.form),(-636,AlphaZeroCrossRowTable.r16.form),(954,AlphaZeroCrossRowTable.r17.form),(106,AlphaZeroCrossRowTable.r18.form)]
private theorem b1w_scan_active43 : scanOk active43 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active43 : valid rows active43 b1w = true := (scan_valid_pairs rows active43 b1w b1wq b1w_scan_active43).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active43 b1w b1wq b1w_scan_active43).2
private def b2w : Weights := [(24,159),(25,159),(28,1113),(29,16)]
private def b2wq : List (ℤ × Form) := [(159,AlphaZeroCrossRowTable.r24.form),(159,AlphaZeroCrossRowTable.r25.form),(1113,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b2w_scan_active43 : scanOk active43 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active43 : valid rows active43 b2w = true := (scan_valid_pairs rows active43 b2w b2wq b2w_scan_active43).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active43 b2w b2wq b2w_scan_active43).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    4807654916 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active43, b1w_valid_active43, b2w_valid_active43⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active44 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 (wb30 ++ (wb31 ++ (wb32)))
    (wb30q ++ (wb31q ++ (wb32q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active44⟩)
    (by simp only [pairs_append, wb30q_eq, wb31q_eq, wb32q_eq])
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active45 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 (wb30 ++ (wb31 ++ (wb32)))
    (wb30q ++ (wb31q ++ (wb32q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active45⟩)
    (by simp only [pairs_append, wb30q_eq, wb31q_eq, wb32q_eq])
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active46 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 (wb30 ++ (wb31 ++ (wb32)))
    (wb30q ++ (wb31q ++ (wb32q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active46⟩)
    (by simp only [pairs_append, wb30q_eq, wb31q_eq, wb32q_eq])
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active47 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 (wb30 ++ (wb31 ++ (wb32)))
    (wb30q ++ (wb31q ++ (wb32q)))
    2403827299 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, wb32_valid_active47⟩)
    (by simp only [pairs_append, wb30q_eq, wb31q_eq, wb32q_eq])
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active48 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active48, wb35_valid_active48⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active49 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active49, wb35_valid_active49⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active50 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active50, wb35_valid_active50⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active51 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 (wb33 ++ (wb34 ++ (wb35)))
    (wb33q ++ (wb34q ++ (wb35q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb33 wb33_valid_common, wb34_valid_active51, wb35_valid_active51⟩)
    (by simp only [pairs_append, wb33q_eq, wb34q_eq, wb35q_eq])
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active52 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active52, wb38_valid_active52⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active53 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active53, wb38_valid_active53⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active54 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active54, wb38_valid_active54⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active55 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 (wb36 ++ (wb37 ++ (wb38)))
    (wb36q ++ (wb37q ++ (wb38q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb36 wb36_valid_common, wb37_valid_active55, wb38_valid_active55⟩)
    (by simp only [pairs_append, wb36q_eq, wb37q_eq, wb38q_eq])
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active56 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 (wb39 ++ (wb37 ++ (wb40)))
    (wb39q ++ (wb37q ++ (wb40q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb39 wb39_valid_common, wb37_valid_active56, wb40_valid_active56⟩)
    (by simp only [pairs_append, wb39q_eq, wb37q_eq, wb40q_eq])
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active57 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 (wb39 ++ (wb37 ++ (wb40)))
    (wb39q ++ (wb37q ++ (wb40q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb39 wb39_valid_common, wb37_valid_active57, wb40_valid_active57⟩)
    (by simp only [pairs_append, wb39q_eq, wb37q_eq, wb40q_eq])
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active58 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 (wb39 ++ (wb37 ++ (wb40)))
    (wb39q ++ (wb37q ++ (wb40q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb39 wb39_valid_common, wb37_valid_active58, wb40_valid_active58⟩)
    (by simp only [pairs_append, wb39q_eq, wb37q_eq, wb40q_eq])
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active59 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 (wb39 ++ (wb37 ++ (wb40)))
    (wb39q ++ (wb37q ++ (wb40q)))
    1385980611323575462 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb39 wb39_valid_common, wb37_valid_active59, wb40_valid_active59⟩)
    (by simp only [pairs_append, wb39q_eq, wb37q_eq, wb40q_eq])
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active60 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 (wb41 ++ (wb42 ++ (wb43)))
    (wb41q ++ (wb42q ++ (wb43q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb41 wb41_valid_common, wb42_valid_active60, wb43_valid_active60⟩)
    (by simp only [pairs_append, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active61 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 (wb41 ++ (wb42 ++ (wb43)))
    (wb41q ++ (wb42q ++ (wb43q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb41 wb41_valid_common, wb42_valid_active61, wb43_valid_active61⟩)
    (by simp only [pairs_append, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active62 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 (wb41 ++ (wb42 ++ (wb43)))
    (wb41q ++ (wb42q ++ (wb43q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb41 wb41_valid_common, wb42_valid_active62, wb43_valid_active62⟩)
    (by simp only [pairs_append, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active63 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 (wb41 ++ (wb42 ++ (wb43)))
    (wb41q ++ (wb42q ++ (wb43q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb41 wb41_valid_common, wb42_valid_active63, wb43_valid_active63⟩)
    (by simp only [pairs_append, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active64 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 (wb44 ++ (wb45 ++ (wb46)))
    (wb44q ++ (wb45q ++ (wb46q)))
    2771914910112267974 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb44 wb44_valid_common, wb45_valid_active64, wb46_valid_active64⟩)
    (by simp only [pairs_append, wb44q_eq, wb45q_eq, wb46q_eq])
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active65 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 (wb44 ++ (wb45 ++ (wb46)))
    (wb44q ++ (wb45q ++ (wb46q)))
    2771914910112267974 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb44 wb44_valid_common, wb45_valid_active65, wb46_valid_active65⟩)
    (by simp only [pairs_append, wb44q_eq, wb45q_eq, wb46q_eq])
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,mw20),(1,mw21),(2,mw22),(3,mw23),(5,mw24),(6,mw25),(8,mw27),(11,277875209297700)]
private def b0wq : List (ℤ × Form) := [(mw20,AlphaZeroCrossRowTable.r0.form),(mw21,AlphaZeroCrossRowTable.r1.form),(mw22,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw24,AlphaZeroCrossRowTable.r5.form),(mw25,AlphaZeroCrossRowTable.r6.form),(mw27,AlphaZeroCrossRowTable.r8.form),(277875209297700,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active66 : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active66 : valid rows active66 b0w = true := (scan_valid_pairs rows active66 b0w b0wq b0w_scan_active66).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active66 b0w b0wq b0w_scan_active66).2
private def b1w : Weights := [(12,mw17),(13,mw26),(16,-92625069765900),(17,mw14),(18,mw27),(23,mw17)]
private def b1wq : List (ℤ × Form) := [(mw17,AlphaZeroCrossRowTable.r12.form),(mw26,AlphaZeroCrossRowTable.r13.form),(-92625069765900,AlphaZeroCrossRowTable.r16.form),(mw14,AlphaZeroCrossRowTable.r17.form),(mw27,AlphaZeroCrossRowTable.r18.form),(mw17,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active66 : scanOk active66 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active66 : valid rows active66 b1w = true := (scan_valid_pairs rows active66 b1w b1wq b1w_scan_active66).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active66 b1w b1wq b1w_scan_active66).2
private def b2w : Weights := [(25,mw15),(28,162093872090325),(30,4)]
private def b2wq : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r25.form),(162093872090325,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r30.form)]
private theorem b2w_scan_active66 : scanOk active66 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active66 : valid rows active66 b2w = true := (scan_valid_pairs rows active66 b2w b2wq b2w_scan_active66).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active66 b2w b2wq b2w_scan_active66).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    2771961222647150924 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active66, b1w_valid_active66, b2w_valid_active66⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,mw20),(1,mw21),(2,mw22),(3,mw23),(5,mw24),(6,mw25),(8,61750046510600),(11,277875209297700)]
private def b0wq : List (ℤ × Form) := [(mw20,AlphaZeroCrossRowTable.r0.form),(mw21,AlphaZeroCrossRowTable.r1.form),(mw22,AlphaZeroCrossRowTable.r2.form),(mw23,AlphaZeroCrossRowTable.r3.form),(mw24,AlphaZeroCrossRowTable.r5.form),(mw25,AlphaZeroCrossRowTable.r6.form),(61750046510600,AlphaZeroCrossRowTable.r8.form),(277875209297700,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active67 : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active67 : valid rows active67 b0w = true := (scan_valid_pairs rows active67 b0w b0wq b0w_scan_active67).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active67 b0w b0wq b0w_scan_active67).2
private def b1w : Weights := [(12,mw15),(13,mw26),(16,-92625069765900),(17,mw14),(18,mw27)]
private def b1wq : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r12.form),(mw26,AlphaZeroCrossRowTable.r13.form),(-92625069765900,AlphaZeroCrossRowTable.r16.form),(mw14,AlphaZeroCrossRowTable.r17.form),(mw27,AlphaZeroCrossRowTable.r18.form)]
private theorem b1w_scan_active67 : scanOk active67 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active67 : valid rows active67 b1w = true := (scan_valid_pairs rows active67 b1w b1wq b1w_scan_active67).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active67 b1w b1wq b1w_scan_active67).2
private def b2w : Weights := [(24,mw15),(25,mw15),(28,162093872090325),(30,4)]
private def b2wq : List (ℤ × Form) := [(mw15,AlphaZeroCrossRowTable.r24.form),(mw15,AlphaZeroCrossRowTable.r25.form),(162093872090325,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r30.form)]
private theorem b2w_scan_active67 : scanOk active67 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active67 : valid rows active67 b2w = true := (scan_valid_pairs rows active67 b2w b2wq b2w_scan_active67).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active67 b2w b2wq b2w_scan_active67).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    2771961222647150924 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active67, b1w_valid_active67, b2w_valid_active67⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active68 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 (wb47 ++ (wb48 ++ (wb49)))
    (wb47q ++ (wb48q ++ (wb49q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb48 wb48_valid_common, wb49_valid_active68⟩)
    (by simp only [pairs_append, wb47q_eq, wb48q_eq, wb49q_eq])
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active69 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 (wb47 ++ (wb48 ++ (wb49)))
    (wb47q ++ (wb48q ++ (wb49q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb48 wb48_valid_common, wb49_valid_active69⟩)
    (by simp only [pairs_append, wb47q_eq, wb48q_eq, wb49q_eq])
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active70 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 (wb47 ++ (wb48 ++ (wb49)))
    (wb47q ++ (wb48q ++ (wb49q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb48 wb48_valid_common, wb49_valid_active70⟩)
    (by simp only [pairs_append, wb47q_eq, wb48q_eq, wb49q_eq])
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active71 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 (wb47 ++ (wb48 ++ (wb49)))
    (wb47q ++ (wb48q ++ (wb49q)))
    1385957455056133987 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb48 wb48_valid_common, wb49_valid_active71⟩)
    (by simp only [pairs_append, wb47q_eq, wb48q_eq, wb49q_eq])
    (by decide +kernel)
end case71
namespace case72
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active72 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active72 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active72 (wb50 ++ (wb51 ++ (wb52)))
    (wb50q ++ (wb51q ++ (wb52q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb50 wb50_valid_common, wb51_valid_active72, wb52_valid_active72⟩)
    (by simp only [pairs_append, wb50q_eq, wb51q_eq, wb52q_eq])
    (by decide +kernel)
end case72
namespace case73
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active73 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active73 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active73 (wb50 ++ (wb51 ++ (wb52)))
    (wb50q ++ (wb51q ++ (wb52q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb50 wb50_valid_common, wb51_valid_active73, wb52_valid_active73⟩)
    (by simp only [pairs_append, wb50q_eq, wb51q_eq, wb52q_eq])
    (by decide +kernel)
end case73
namespace case74
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active74 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active74 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active74 (wb50 ++ (wb51 ++ (wb52)))
    (wb50q ++ (wb51q ++ (wb52q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb50 wb50_valid_common, wb51_valid_active74, wb52_valid_active74⟩)
    (by simp only [pairs_append, wb50q_eq, wb51q_eq, wb52q_eq])
    (by decide +kernel)
end case74
namespace case75
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active75 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active75 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active75 (wb50 ++ (wb51 ++ (wb52)))
    (wb50q ++ (wb51q ++ (wb52q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb50 wb50_valid_common, wb51_valid_active75, wb52_valid_active75⟩)
    (by simp only [pairs_append, wb50q_eq, wb51q_eq, wb52q_eq])
    (by decide +kernel)
end case75
namespace case76
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active76 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active76 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active76 (wb53 ++ (wb54 ++ (wb55)))
    (wb53q ++ (wb54q ++ (wb55q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb53 wb53_valid_common, wb54_valid_active76, wb55_valid_active76⟩)
    (by simp only [pairs_append, wb53q_eq, wb54q_eq, wb55q_eq])
    (by decide +kernel)
end case76
namespace case77
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active77 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active77 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active77 (wb53 ++ (wb54 ++ (wb55)))
    (wb53q ++ (wb54q ++ (wb55q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb53 wb53_valid_common, wb54_valid_active77, wb55_valid_active77⟩)
    (by simp only [pairs_append, wb53q_eq, wb54q_eq, wb55q_eq])
    (by decide +kernel)
end case77
namespace case78
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active78 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active78 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active78 (wb53 ++ (wb54 ++ (wb55)))
    (wb53q ++ (wb54q ++ (wb55q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb53 wb53_valid_common, wb54_valid_active78, wb55_valid_active78⟩)
    (by simp only [pairs_append, wb53q_eq, wb54q_eq, wb55q_eq])
    (by decide +kernel)
end case78
namespace case79
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active79 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active79 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active79 (wb53 ++ (wb54 ++ (wb55)))
    (wb53q ++ (wb54q ++ (wb55q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb53 wb53_valid_common, wb54_valid_active79, wb55_valid_active79⟩)
    (by simp only [pairs_append, wb53q_eq, wb54q_eq, wb55q_eq])
    (by decide +kernel)
end case79
namespace case80
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active80 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active80 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active80 (wb56 ++ (wb54 ++ (wb57)))
    (wb56q ++ (wb54q ++ (wb57q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb56 wb56_valid_common, wb54_valid_active80, wb57_valid_active80⟩)
    (by simp only [pairs_append, wb56q_eq, wb54q_eq, wb57q_eq])
    (by decide +kernel)
end case80
namespace case81
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active81 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active81 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active81 (wb56 ++ (wb54 ++ (wb57)))
    (wb56q ++ (wb54q ++ (wb57q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb56 wb56_valid_common, wb54_valid_active81, wb57_valid_active81⟩)
    (by simp only [pairs_append, wb56q_eq, wb54q_eq, wb57q_eq])
    (by decide +kernel)
end case81
namespace case82
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active82 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active82 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active82 (wb56 ++ (wb54 ++ (wb57)))
    (wb56q ++ (wb54q ++ (wb57q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb56 wb56_valid_common, wb54_valid_active82, wb57_valid_active82⟩)
    (by simp only [pairs_append, wb56q_eq, wb54q_eq, wb57q_eq])
    (by decide +kernel)
end case82
namespace case83
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active83 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active83 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active83 (wb56 ++ (wb54 ++ (wb57)))
    (wb56q ++ (wb54q ++ (wb57q)))
    350993937752954210 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb56 wb56_valid_common, wb54_valid_active83, wb57_valid_active83⟩)
    (by simp only [pairs_append, wb56q_eq, wb54q_eq, wb57q_eq])
    (by decide +kernel)
end case83
namespace case84
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active84 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active84 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active84 (wb58 ++ (wb59 ++ (wb60)))
    (wb58q ++ (wb59q ++ (wb60q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb58 wb58_valid_common, wb59_valid_active84, wb60_valid_active84⟩)
    (by simp only [pairs_append, wb58q_eq, wb59q_eq, wb60q_eq])
    (by decide +kernel)
end case84
namespace case85
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active85 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active85 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active85 (wb58 ++ (wb59 ++ (wb60)))
    (wb58q ++ (wb59q ++ (wb60q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb58 wb58_valid_common, wb59_valid_active85, wb60_valid_active85⟩)
    (by simp only [pairs_append, wb58q_eq, wb59q_eq, wb60q_eq])
    (by decide +kernel)
end case85
namespace case86
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active86 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active86 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active86 (wb58 ++ (wb59 ++ (wb60)))
    (wb58q ++ (wb59q ++ (wb60q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb58 wb58_valid_common, wb59_valid_active86, wb60_valid_active86⟩)
    (by simp only [pairs_append, wb58q_eq, wb59q_eq, wb60q_eq])
    (by decide +kernel)
end case86
namespace case87
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active87 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active87 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active87 (wb58 ++ (wb59 ++ (wb60)))
    (wb58q ++ (wb59q ++ (wb60q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb58 wb58_valid_common, wb59_valid_active87, wb60_valid_active87⟩)
    (by simp only [pairs_append, wb58q_eq, wb59q_eq, wb60q_eq])
    (by decide +kernel)
end case87
namespace case88
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active88 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active88 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active88 (wb61 ++ (wb62 ++ (wb63)))
    (wb61q ++ (wb62q ++ (wb63q)))
    701976297387162094 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb61 wb61_valid_common, wb62_valid_active88, wb63_valid_active88⟩)
    (by simp only [pairs_append, wb61q_eq, wb62q_eq, wb63q_eq])
    (by decide +kernel)
end case88
namespace case89
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active89 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active89 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active89 (wb61 ++ (wb62 ++ (wb63)))
    (wb61q ++ (wb62q ++ (wb63q)))
    701976297387162094 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb61 wb61_valid_common, wb62_valid_active89, wb63_valid_active89⟩)
    (by simp only [pairs_append, wb61q_eq, wb62q_eq, wb63q_eq])
    (by decide +kernel)
end case89
namespace case90
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active90 i = true → Holds x i
private def b0w : Weights := [(0,mw41),(1,mw42),(2,mw43),(3,6458172892),(5,mw44),(6,mw45),(8,mw47),(11,69468712477956)]
private def b0wq : List (ℤ × Form) := [(mw41,AlphaZeroCrossRowTable.r0.form),(mw42,AlphaZeroCrossRowTable.r1.form),(mw43,AlphaZeroCrossRowTable.r2.form),(6458172892,AlphaZeroCrossRowTable.r3.form),(mw44,AlphaZeroCrossRowTable.r5.form),(mw45,AlphaZeroCrossRowTable.r6.form),(mw47,AlphaZeroCrossRowTable.r8.form),(69468712477956,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active90 : scanOk active90 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active90 : valid rows active90 b0w = true := (scan_valid_pairs rows active90 b0w b0wq b0w_scan_active90).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active90 b0w b0wq b0w_scan_active90).2
private def b1w : Weights := [(12,mw38),(13,mw46),(16,-23156237492652),(17,mw35),(18,mw47),(23,mw38)]
private def b1wq : List (ℤ × Form) := [(mw38,AlphaZeroCrossRowTable.r12.form),(mw46,AlphaZeroCrossRowTable.r13.form),(-23156237492652,AlphaZeroCrossRowTable.r16.form),(mw35,AlphaZeroCrossRowTable.r17.form),(mw47,AlphaZeroCrossRowTable.r18.form),(mw38,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active90 : scanOk active90 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active90 : valid rows active90 b1w = true := (scan_valid_pairs rows active90 b1w b1wq b1w_scan_active90).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active90 b1w b1wq b1w_scan_active90).2
private def b2w : Weights := [(25,mw36),(28,40523415612141),(31,4)]
private def b2wq : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r25.form),(40523415612141,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r31.form)]
private theorem b2w_scan_active90 : scanOk active90 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active90 : valid rows active90 b2w = true := (scan_valid_pairs rows active90 b2w b2wq b2w_scan_active90).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active90 b2w b2wq b2w_scan_active90).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active90 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    701987875505908420 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active90, b1w_valid_active90, b2w_valid_active90⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case90
namespace case91
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active91 i = true → Holds x i
private def b0w : Weights := [(0,mw41),(1,mw42),(2,mw43),(3,6458172892),(5,mw44),(6,mw45),(8,15437491661768),(11,69468712477956)]
private def b0wq : List (ℤ × Form) := [(mw41,AlphaZeroCrossRowTable.r0.form),(mw42,AlphaZeroCrossRowTable.r1.form),(mw43,AlphaZeroCrossRowTable.r2.form),(6458172892,AlphaZeroCrossRowTable.r3.form),(mw44,AlphaZeroCrossRowTable.r5.form),(mw45,AlphaZeroCrossRowTable.r6.form),(15437491661768,AlphaZeroCrossRowTable.r8.form),(69468712477956,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active91 : scanOk active91 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active91 : valid rows active91 b0w = true := (scan_valid_pairs rows active91 b0w b0wq b0w_scan_active91).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active91 b0w b0wq b0w_scan_active91).2
private def b1w : Weights := [(12,mw36),(13,mw46),(16,-23156237492652),(17,mw35),(18,mw47)]
private def b1wq : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r12.form),(mw46,AlphaZeroCrossRowTable.r13.form),(-23156237492652,AlphaZeroCrossRowTable.r16.form),(mw35,AlphaZeroCrossRowTable.r17.form),(mw47,AlphaZeroCrossRowTable.r18.form)]
private theorem b1w_scan_active91 : scanOk active91 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active91 : valid rows active91 b1w = true := (scan_valid_pairs rows active91 b1w b1wq b1w_scan_active91).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active91 b1w b1wq b1w_scan_active91).2
private def b2w : Weights := [(24,mw36),(25,mw36),(28,40523415612141),(31,4)]
private def b2wq : List (ℤ × Form) := [(mw36,AlphaZeroCrossRowTable.r24.form),(mw36,AlphaZeroCrossRowTable.r25.form),(40523415612141,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r31.form)]
private theorem b2w_scan_active91 : scanOk active91 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active91 : valid rows active91 b2w = true := (scan_valid_pairs rows active91 b2w b2wq b2w_scan_active91).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active91 b2w b2wq b2w_scan_active91).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active91 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    701987875505908420 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active91, b1w_valid_active91, b2w_valid_active91⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case91
namespace case92
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active92 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active92 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active92 (wb64 ++ (wb65 ++ (wb66)))
    (wb64q ++ (wb65q ++ (wb66q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb64 wb64_valid_common, valid_mono rows mono wb65 wb65_valid_common, wb66_valid_active92⟩)
    (by simp only [pairs_append, wb64q_eq, wb65q_eq, wb66q_eq])
    (by decide +kernel)
end case92
namespace case93
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active93 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active93 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active93 (wb64 ++ (wb65 ++ (wb66)))
    (wb64q ++ (wb65q ++ (wb66q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb64 wb64_valid_common, valid_mono rows mono wb65 wb65_valid_common, wb66_valid_active93⟩)
    (by simp only [pairs_append, wb64q_eq, wb65q_eq, wb66q_eq])
    (by decide +kernel)
end case93
namespace case94
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active94 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active94 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active94 (wb64 ++ (wb65 ++ (wb66)))
    (wb64q ++ (wb65q ++ (wb66q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb64 wb64_valid_common, valid_mono rows mono wb65 wb65_valid_common, wb66_valid_active94⟩)
    (by simp only [pairs_append, wb64q_eq, wb65q_eq, wb66q_eq])
    (by decide +kernel)
end case94
namespace case95
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active95 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active95 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active95 (wb64 ++ (wb65 ++ (wb66)))
    (wb64q ++ (wb65q ++ (wb66q)))
    350988148693581047 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb64 wb64_valid_common, valid_mono rows mono wb65 wb65_valid_common, wb66_valid_active95⟩)
    (by simp only [pairs_append, wb64q_eq, wb65q_eq, wb66q_eq])
    (by decide +kernel)
end case95
namespace case96
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active96 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active96 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active96 (wb67 ++ (wb68 ++ (wb69)))
    (wb67q ++ (wb68q ++ (wb69q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb67 wb67_valid_common, wb68_valid_active96, wb69_valid_active96⟩)
    (by simp only [pairs_append, wb67q_eq, wb68q_eq, wb69q_eq])
    (by decide +kernel)
end case96
namespace case97
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active97 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active97 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active97 (wb67 ++ (wb68 ++ (wb69)))
    (wb67q ++ (wb68q ++ (wb69q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb67 wb67_valid_common, wb68_valid_active97, wb69_valid_active97⟩)
    (by simp only [pairs_append, wb67q_eq, wb68q_eq, wb69q_eq])
    (by decide +kernel)
end case97
namespace case98
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active98 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active98 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active98 (wb67 ++ (wb68 ++ (wb69)))
    (wb67q ++ (wb68q ++ (wb69q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb67 wb67_valid_common, wb68_valid_active98, wb69_valid_active98⟩)
    (by simp only [pairs_append, wb67q_eq, wb68q_eq, wb69q_eq])
    (by decide +kernel)
end case98
namespace case99
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active99 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active99 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active99 (wb67 ++ (wb68 ++ (wb69)))
    (wb67q ++ (wb68q ++ (wb69q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb67 wb67_valid_common, wb68_valid_active99, wb69_valid_active99⟩)
    (by simp only [pairs_append, wb67q_eq, wb68q_eq, wb69q_eq])
    (by decide +kernel)
end case99
namespace case100
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active100 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active100 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active100 (wb70 ++ (wb71 ++ (wb72)))
    (wb70q ++ (wb71q ++ (wb72q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb70 wb70_valid_common, wb71_valid_active100, wb72_valid_active100⟩)
    (by simp only [pairs_append, wb70q_eq, wb71q_eq, wb72q_eq])
    (by decide +kernel)
end case100
namespace case101
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active101 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active101 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active101 (wb70 ++ (wb71 ++ (wb72)))
    (wb70q ++ (wb71q ++ (wb72q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb70 wb70_valid_common, wb71_valid_active101, wb72_valid_active101⟩)
    (by simp only [pairs_append, wb70q_eq, wb71q_eq, wb72q_eq])
    (by decide +kernel)
end case101
namespace case102
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active102 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active102 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active102 (wb70 ++ (wb71 ++ (wb72)))
    (wb70q ++ (wb71q ++ (wb72q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb70 wb70_valid_common, wb71_valid_active102, wb72_valid_active102⟩)
    (by simp only [pairs_append, wb70q_eq, wb71q_eq, wb72q_eq])
    (by decide +kernel)
end case102
namespace case103
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active103 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active103 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active103 (wb70 ++ (wb71 ++ (wb72)))
    (wb70q ++ (wb71q ++ (wb72q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb70 wb70_valid_common, wb71_valid_active103, wb72_valid_active103⟩)
    (by simp only [pairs_append, wb70q_eq, wb71q_eq, wb72q_eq])
    (by decide +kernel)
end case103
namespace case104
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active104 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active104 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active104 (wb73 ++ (wb71 ++ (wb74)))
    (wb73q ++ (wb71q ++ (wb74q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb73 wb73_valid_common, wb71_valid_active104, wb74_valid_active104⟩)
    (by simp only [pairs_append, wb73q_eq, wb71q_eq, wb74q_eq])
    (by decide +kernel)
end case104
namespace case105
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active105 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active105 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active105 (wb73 ++ (wb71 ++ (wb74)))
    (wb73q ++ (wb71q ++ (wb74q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb73 wb73_valid_common, wb71_valid_active105, wb74_valid_active105⟩)
    (by simp only [pairs_append, wb73q_eq, wb71q_eq, wb74q_eq])
    (by decide +kernel)
end case105
namespace case106
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active106 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active106 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active106 (wb73 ++ (wb71 ++ (wb74)))
    (wb73q ++ (wb71q ++ (wb74q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb73 wb73_valid_common, wb71_valid_active106, wb74_valid_active106⟩)
    (by simp only [pairs_append, wb73q_eq, wb71q_eq, wb74q_eq])
    (by decide +kernel)
end case106
namespace case107
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active107 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active107 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active107 (wb73 ++ (wb71 ++ (wb74)))
    (wb73q ++ (wb71q ++ (wb74q)))
    2771961204264285142 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb73 wb73_valid_common, wb71_valid_active107, wb74_valid_active107⟩)
    (by simp only [pairs_append, wb73q_eq, wb71q_eq, wb74q_eq])
    (by decide +kernel)
end case107
namespace case108
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active108 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active108 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active108 (wb75 ++ (wb76 ++ (wb77)))
    (wb75q ++ (wb76q ++ (wb77q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb75 wb75_valid_common, wb76_valid_active108, wb77_valid_active108⟩)
    (by simp only [pairs_append, wb75q_eq, wb76q_eq, wb77q_eq])
    (by decide +kernel)
end case108
namespace case109
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active109 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active109 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active109 (wb75 ++ (wb76 ++ (wb77)))
    (wb75q ++ (wb76q ++ (wb77q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb75 wb75_valid_common, wb76_valid_active109, wb77_valid_active109⟩)
    (by simp only [pairs_append, wb75q_eq, wb76q_eq, wb77q_eq])
    (by decide +kernel)
end case109
namespace case110
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active110 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active110 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active110 (wb75 ++ (wb76 ++ (wb77)))
    (wb75q ++ (wb76q ++ (wb77q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb75 wb75_valid_common, wb76_valid_active110, wb77_valid_active110⟩)
    (by simp only [pairs_append, wb75q_eq, wb76q_eq, wb77q_eq])
    (by decide +kernel)
end case110
namespace case111
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active111 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active111 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active111 (wb75 ++ (wb76 ++ (wb77)))
    (wb75q ++ (wb76q ++ (wb77q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb75 wb75_valid_common, wb76_valid_active111, wb77_valid_active111⟩)
    (by simp only [pairs_append, wb75q_eq, wb76q_eq, wb77q_eq])
    (by decide +kernel)
end case111
namespace case112
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active112 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active112 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active112 (wb78 ++ (wb79 ++ (wb80)))
    (wb78q ++ (wb79q ++ (wb80q)))
    5543829783459397430 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb78 wb78_valid_common, wb79_valid_active112, wb80_valid_active112⟩)
    (by simp only [pairs_append, wb78q_eq, wb79q_eq, wb80q_eq])
    (by decide +kernel)
end case112
namespace case113
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active113 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active113 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active113 (wb78 ++ (wb79 ++ (wb80)))
    (wb78q ++ (wb79q ++ (wb80q)))
    5543829783459397430 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb78 wb78_valid_common, wb79_valid_active113, wb80_valid_active113⟩)
    (by simp only [pairs_append, wb78q_eq, wb79q_eq, wb80q_eq])
    (by decide +kernel)
end case113
namespace case114
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active114 i = true → Holds x i
private def b0w : Weights := [(0,mw60),(1,mw61),(2,mw62),(3,24913130144),(5,mw63),(6,mw64),(8,mw66),(11,555750415037124)]
private def b0wq : List (ℤ × Form) := [(mw60,AlphaZeroCrossRowTable.r0.form),(mw61,AlphaZeroCrossRowTable.r1.form),(mw62,AlphaZeroCrossRowTable.r2.form),(24913130144,AlphaZeroCrossRowTable.r3.form),(mw63,AlphaZeroCrossRowTable.r5.form),(mw64,AlphaZeroCrossRowTable.r6.form),(mw66,AlphaZeroCrossRowTable.r8.form),(555750415037124,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active114 : scanOk active114 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active114 : valid rows active114 b0w = true := (scan_valid_pairs rows active114 b0w b0wq b0w_scan_active114).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active114 b0w b0wq b0w_scan_active114).2
private def b1w : Weights := [(12,mw57),(13,mw65),(16,-185250138345708),(17,mw54),(18,mw66),(23,mw57)]
private def b1wq : List (ℤ × Form) := [(mw57,AlphaZeroCrossRowTable.r12.form),(mw65,AlphaZeroCrossRowTable.r13.form),(-185250138345708,AlphaZeroCrossRowTable.r16.form),(mw54,AlphaZeroCrossRowTable.r17.form),(mw66,AlphaZeroCrossRowTable.r18.form),(mw57,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active114 : scanOk active114 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active114 : valid rows active114 b1w = true := (scan_valid_pairs rows active114 b1w b1wq b1w_scan_active114).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active114 b1w b1wq b1w_scan_active114).2
private def b2w : Weights := [(25,mw55),(28,324187742104989),(32,4)]
private def b2wq : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r25.form),(324187742104989,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r32.form)]
private theorem b2w_scan_active114 : scanOk active114 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active114 : valid rows active114 b2w = true := (scan_valid_pairs rows active114 b2w b2wq b2w_scan_active114).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active114 b2w b2wq b2w_scan_active114).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active114 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5543922408528570284 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active114, b1w_valid_active114, b2w_valid_active114⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case114
namespace case115
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active115 i = true → Holds x i
private def b0w : Weights := [(0,mw60),(1,mw61),(2,mw62),(3,24913130144),(5,mw63),(6,mw64),(8,123500092230472),(11,555750415037124)]
private def b0wq : List (ℤ × Form) := [(mw60,AlphaZeroCrossRowTable.r0.form),(mw61,AlphaZeroCrossRowTable.r1.form),(mw62,AlphaZeroCrossRowTable.r2.form),(24913130144,AlphaZeroCrossRowTable.r3.form),(mw63,AlphaZeroCrossRowTable.r5.form),(mw64,AlphaZeroCrossRowTable.r6.form),(123500092230472,AlphaZeroCrossRowTable.r8.form),(555750415037124,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active115 : scanOk active115 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active115 : valid rows active115 b0w = true := (scan_valid_pairs rows active115 b0w b0wq b0w_scan_active115).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active115 b0w b0wq b0w_scan_active115).2
private def b1w : Weights := [(12,mw55),(13,mw65),(16,-185250138345708),(17,mw54),(18,mw66)]
private def b1wq : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r12.form),(mw65,AlphaZeroCrossRowTable.r13.form),(-185250138345708,AlphaZeroCrossRowTable.r16.form),(mw54,AlphaZeroCrossRowTable.r17.form),(mw66,AlphaZeroCrossRowTable.r18.form)]
private theorem b1w_scan_active115 : scanOk active115 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active115 : valid rows active115 b1w = true := (scan_valid_pairs rows active115 b1w b1wq b1w_scan_active115).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active115 b1w b1wq b1w_scan_active115).2
private def b2w : Weights := [(24,mw55),(25,mw55),(28,324187742104989),(32,4)]
private def b2wq : List (ℤ × Form) := [(mw55,AlphaZeroCrossRowTable.r24.form),(mw55,AlphaZeroCrossRowTable.r25.form),(324187742104989,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r32.form)]
private theorem b2w_scan_active115 : scanOk active115 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active115 : valid rows active115 b2w = true := (scan_valid_pairs rows active115 b2w b2wq b2w_scan_active115).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active115 b2w b2wq b2w_scan_active115).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active115 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5543922408528570284 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active115, b1w_valid_active115, b2w_valid_active115⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case115
namespace case116
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active116 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active116 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active116 (wb81 ++ (wb82 ++ (wb83)))
    (wb81q ++ (wb82q ++ (wb83q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb81 wb81_valid_common, valid_mono rows mono wb82 wb82_valid_common, wb83_valid_active116⟩)
    (by simp only [pairs_append, wb81q_eq, wb82q_eq, wb83q_eq])
    (by decide +kernel)
end case116
namespace case117
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active117 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active117 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active117 (wb81 ++ (wb82 ++ (wb83)))
    (wb81q ++ (wb82q ++ (wb83q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb81 wb81_valid_common, valid_mono rows mono wb82 wb82_valid_common, wb83_valid_active117⟩)
    (by simp only [pairs_append, wb81q_eq, wb82q_eq, wb83q_eq])
    (by decide +kernel)
end case117
namespace case118
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active118 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active118 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active118 (wb81 ++ (wb82 ++ (wb83)))
    (wb81q ++ (wb82q ++ (wb83q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb81 wb81_valid_common, valid_mono rows mono wb82 wb82_valid_common, wb83_valid_active118⟩)
    (by simp only [pairs_append, wb81q_eq, wb82q_eq, wb83q_eq])
    (by decide +kernel)
end case118
namespace case119
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active119 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active119 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active119 (wb81 ++ (wb82 ++ (wb83)))
    (wb81q ++ (wb82q ++ (wb83q)))
    2771914891729698715 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb81 wb81_valid_common, valid_mono rows mono wb82 wb82_valid_common, wb83_valid_active119⟩)
    (by simp only [pairs_append, wb81q_eq, wb82q_eq, wb83q_eq])
    (by decide +kernel)
end case119
namespace case120
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active120 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active120 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active120 (wb84 ++ (wb85 ++ (wb86)))
    (wb84q ++ (wb85q ++ (wb86q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb84 wb84_valid_common, wb85_valid_active120, wb86_valid_active120⟩)
    (by simp only [pairs_append, wb84q_eq, wb85q_eq, wb86q_eq])
    (by decide +kernel)
end case120
namespace case121
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active121 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active121 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active121 (wb84 ++ (wb85 ++ (wb86)))
    (wb84q ++ (wb85q ++ (wb86q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb84 wb84_valid_common, wb85_valid_active121, wb86_valid_active121⟩)
    (by simp only [pairs_append, wb84q_eq, wb85q_eq, wb86q_eq])
    (by decide +kernel)
end case121
namespace case122
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active122 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active122 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active122 (wb84 ++ (wb85 ++ (wb86)))
    (wb84q ++ (wb85q ++ (wb86q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb84 wb84_valid_common, wb85_valid_active122, wb86_valid_active122⟩)
    (by simp only [pairs_append, wb84q_eq, wb85q_eq, wb86q_eq])
    (by decide +kernel)
end case122
namespace case123
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active123 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active123 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active123 (wb84 ++ (wb85 ++ (wb86)))
    (wb84q ++ (wb85q ++ (wb86q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb84 wb84_valid_common, wb85_valid_active123, wb86_valid_active123⟩)
    (by simp only [pairs_append, wb84q_eq, wb85q_eq, wb86q_eq])
    (by decide +kernel)
end case123
namespace case124
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active124 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active124 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active124 (wb87 ++ (wb88 ++ (wb89)))
    (wb87q ++ (wb88q ++ (wb89q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb87 wb87_valid_common, wb88_valid_active124, wb89_valid_active124⟩)
    (by simp only [pairs_append, wb87q_eq, wb88q_eq, wb89q_eq])
    (by decide +kernel)
end case124
namespace case125
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active125 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active125 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active125 (wb87 ++ (wb88 ++ (wb89)))
    (wb87q ++ (wb88q ++ (wb89q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb87 wb87_valid_common, wb88_valid_active125, wb89_valid_active125⟩)
    (by simp only [pairs_append, wb87q_eq, wb88q_eq, wb89q_eq])
    (by decide +kernel)
end case125
namespace case126
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active126 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active126 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active126 (wb87 ++ (wb88 ++ (wb89)))
    (wb87q ++ (wb88q ++ (wb89q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb87 wb87_valid_common, wb88_valid_active126, wb89_valid_active126⟩)
    (by simp only [pairs_append, wb87q_eq, wb88q_eq, wb89q_eq])
    (by decide +kernel)
end case126
namespace case127
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active127 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active127 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active127 (wb87 ++ (wb88 ++ (wb89)))
    (wb87q ++ (wb88q ++ (wb89q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb87 wb87_valid_common, wb88_valid_active127, wb89_valid_active127⟩)
    (by simp only [pairs_append, wb87q_eq, wb88q_eq, wb89q_eq])
    (by decide +kernel)
end case127
namespace case128
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active128 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active128 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active128 (wb90 ++ (wb88 ++ (wb91)))
    (wb90q ++ (wb88q ++ (wb91q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb90 wb90_valid_common, wb88_valid_active128, wb91_valid_active128⟩)
    (by simp only [pairs_append, wb90q_eq, wb88q_eq, wb91q_eq])
    (by decide +kernel)
end case128
namespace case129
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active129 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active129 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active129 (wb90 ++ (wb88 ++ (wb91)))
    (wb90q ++ (wb88q ++ (wb91q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb90 wb90_valid_common, wb88_valid_active129, wb91_valid_active129⟩)
    (by simp only [pairs_append, wb90q_eq, wb88q_eq, wb91q_eq])
    (by decide +kernel)
end case129
namespace case130
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active130 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active130 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active130 (wb90 ++ (wb88 ++ (wb91)))
    (wb90q ++ (wb88q ++ (wb91q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb90 wb90_valid_common, wb88_valid_active130, wb91_valid_active130⟩)
    (by simp only [pairs_append, wb90q_eq, wb88q_eq, wb91q_eq])
    (by decide +kernel)
end case130
namespace case131
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active131 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active131 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active131 (wb90 ++ (wb88 ++ (wb91)))
    (wb90q ++ (wb88q ++ (wb91q)))
    2807951483640767898 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb90 wb90_valid_common, wb88_valid_active131, wb91_valid_active131⟩)
    (by simp only [pairs_append, wb90q_eq, wb88q_eq, wb91q_eq])
    (by decide +kernel)
end case131
namespace case132
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active132 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active132 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active132 (wb92 ++ (wb93 ++ (wb94)))
    (wb92q ++ (wb93q ++ (wb94q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb92 wb92_valid_common, wb93_valid_active132, wb94_valid_active132⟩)
    (by simp only [pairs_append, wb92q_eq, wb93q_eq, wb94q_eq])
    (by decide +kernel)
end case132
namespace case133
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active133 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active133 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active133 (wb92 ++ (wb93 ++ (wb94)))
    (wb92q ++ (wb93q ++ (wb94q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb92 wb92_valid_common, wb93_valid_active133, wb94_valid_active133⟩)
    (by simp only [pairs_append, wb92q_eq, wb93q_eq, wb94q_eq])
    (by decide +kernel)
end case133
namespace case134
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active134 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active134 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active134 (wb92 ++ (wb93 ++ (wb94)))
    (wb92q ++ (wb93q ++ (wb94q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb92 wb92_valid_common, wb93_valid_active134, wb94_valid_active134⟩)
    (by simp only [pairs_append, wb92q_eq, wb93q_eq, wb94q_eq])
    (by decide +kernel)
end case134
namespace case135
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active135 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active135 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active135 (wb92 ++ (wb93 ++ (wb94)))
    (wb92q ++ (wb93q ++ (wb94q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb92 wb92_valid_common, wb93_valid_active135, wb94_valid_active135⟩)
    (by simp only [pairs_append, wb92q_eq, wb93q_eq, wb94q_eq])
    (by decide +kernel)
end case135
namespace case136
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active136 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active136 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active136 (wb95 ++ (wb96 ++ (wb97)))
    (wb95q ++ (wb96q ++ (wb97q)))
    5615810342332158234 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb95 wb95_valid_common, wb96_valid_active136, wb97_valid_active136⟩)
    (by simp only [pairs_append, wb95q_eq, wb96q_eq, wb97q_eq])
    (by decide +kernel)
end case136
namespace case137
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active137 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active137 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active137 (wb95 ++ (wb96 ++ (wb97)))
    (wb95q ++ (wb96q ++ (wb97q)))
    5615810342332158234 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb95 wb95_valid_common, wb96_valid_active137, wb97_valid_active137⟩)
    (by simp only [pairs_append, wb95q_eq, wb96q_eq, wb97q_eq])
    (by decide +kernel)
end case137
namespace case138
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active138 i = true → Holds x i
private def b0w : Weights := [(0,mw80),(1,mw81),(2,mw82),(3,51665383136),(5,mw83),(6,mw84),(8,mw86),(11,555749696265372)]
private def b0wq : List (ℤ × Form) := [(mw80,AlphaZeroCrossRowTable.r0.form),(mw81,AlphaZeroCrossRowTable.r1.form),(mw82,AlphaZeroCrossRowTable.r2.form),(51665383136,AlphaZeroCrossRowTable.r3.form),(mw83,AlphaZeroCrossRowTable.r5.form),(mw84,AlphaZeroCrossRowTable.r6.form),(mw86,AlphaZeroCrossRowTable.r8.form),(555749696265372,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active138 : scanOk active138 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active138 : valid rows active138 b0w = true := (scan_valid_pairs rows active138 b0w b0wq b0w_scan_active138).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active138 b0w b0wq b0w_scan_active138).2
private def b1w : Weights := [(12,mw77),(13,mw85),(16,-185249898755124),(17,mw74),(18,mw86),(23,mw77)]
private def b1wq : List (ℤ × Form) := [(mw77,AlphaZeroCrossRowTable.r12.form),(mw85,AlphaZeroCrossRowTable.r13.form),(-185249898755124,AlphaZeroCrossRowTable.r16.form),(mw74,AlphaZeroCrossRowTable.r17.form),(mw86,AlphaZeroCrossRowTable.r18.form),(mw77,AlphaZeroCrossRowTable.r23.form)]
private theorem b1w_scan_active138 : scanOk active138 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active138 : valid rows active138 b1w = true := (scan_valid_pairs rows active138 b1w b1wq b1w_scan_active138).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active138 b1w b1wq b1w_scan_active138).2
private def b2w : Weights := [(25,mw75),(28,324187322821467),(33,4)]
private def b2wq : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r25.form),(324187322821467,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r33.form)]
private theorem b2w_scan_active138 : scanOk active138 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active138 : valid rows active138 b2w = true := (scan_valid_pairs rows active138 b2w b2wq b2w_scan_active138).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active138 b2w b2wq b2w_scan_active138).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active138 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5615902967281535796 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active138, b1w_valid_active138, b2w_valid_active138⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case138
namespace case139
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active139 i = true → Holds x i
private def b0w : Weights := [(0,mw80),(1,mw81),(2,mw82),(3,51665383136),(5,mw83),(6,mw84),(8,123499932503416),(11,555749696265372)]
private def b0wq : List (ℤ × Form) := [(mw80,AlphaZeroCrossRowTable.r0.form),(mw81,AlphaZeroCrossRowTable.r1.form),(mw82,AlphaZeroCrossRowTable.r2.form),(51665383136,AlphaZeroCrossRowTable.r3.form),(mw83,AlphaZeroCrossRowTable.r5.form),(mw84,AlphaZeroCrossRowTable.r6.form),(123499932503416,AlphaZeroCrossRowTable.r8.form),(555749696265372,AlphaZeroCrossRowTable.r11.form)]
private theorem b0w_scan_active139 : scanOk active139 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active139 : valid rows active139 b0w = true := (scan_valid_pairs rows active139 b0w b0wq b0w_scan_active139).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active139 b0w b0wq b0w_scan_active139).2
private def b1w : Weights := [(12,mw75),(13,mw85),(16,-185249898755124),(17,mw74),(18,mw86)]
private def b1wq : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r12.form),(mw85,AlphaZeroCrossRowTable.r13.form),(-185249898755124,AlphaZeroCrossRowTable.r16.form),(mw74,AlphaZeroCrossRowTable.r17.form),(mw86,AlphaZeroCrossRowTable.r18.form)]
private theorem b1w_scan_active139 : scanOk active139 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active139 : valid rows active139 b1w = true := (scan_valid_pairs rows active139 b1w b1wq b1w_scan_active139).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active139 b1w b1wq b1w_scan_active139).2
private def b2w : Weights := [(24,mw75),(25,mw75),(28,324187322821467),(33,4)]
private def b2wq : List (ℤ × Form) := [(mw75,AlphaZeroCrossRowTable.r24.form),(mw75,AlphaZeroCrossRowTable.r25.form),(324187322821467,AlphaZeroCrossRowTable.r28.form),(4,AlphaZeroCrossRowTable.r33.form)]
private theorem b2w_scan_active139 : scanOk active139 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active139 : valid rows active139 b2w = true := (scan_valid_pairs rows active139 b2w b2wq b2w_scan_active139).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active139 b2w b2wq b2w_scan_active139).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active139 (b0w ++ (b1w ++ (b2w)))
    (b0wq ++ (b1wq ++ (b2wq)))
    5615902967281535796 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active139, b1w_valid_active139, b2w_valid_active139⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq])
    (by decide +kernel)
end case139
namespace case140
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active140 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active140 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active140 (wb98 ++ (wb99 ++ (wb100)))
    (wb98q ++ (wb99q ++ (wb100q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, wb100_valid_active140⟩)
    (by simp only [pairs_append, wb98q_eq, wb99q_eq, wb100q_eq])
    (by decide +kernel)
end case140
namespace case141
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active141 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active141 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active141 (wb98 ++ (wb99 ++ (wb100)))
    (wb98q ++ (wb99q ++ (wb100q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, wb100_valid_active141⟩)
    (by simp only [pairs_append, wb98q_eq, wb99q_eq, wb100q_eq])
    (by decide +kernel)
end case141
namespace case142
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active142 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active142 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active142 (wb98 ++ (wb99 ++ (wb100)))
    (wb98q ++ (wb99q ++ (wb100q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, wb100_valid_active142⟩)
    (by simp only [pairs_append, wb98q_eq, wb99q_eq, wb100q_eq])
    (by decide +kernel)
end case142
namespace case143
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active143 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active143 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active143 (wb98 ++ (wb99 ++ (wb100)))
    (wb98q ++ (wb99q ++ (wb100q)))
    2807905171166079117 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, wb100_valid_active143⟩)
    (by simp only [pairs_append, wb98q_eq, wb99q_eq, wb100q_eq])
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (29999 : ℚ))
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
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (433774 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate29 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(214 : ℚ)) * (x 4)) + ((-(214 : ℚ)) * (x 5)) + ((938 : ℚ) * (x 6)) + ((-(214 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaZeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 2)) + ((487866514646810 : ℚ) * (x 4)) + ((243873668698644 : ℚ) * (x 5)) + ((-(167009307299242 : ℚ)) * (x 6)) + ((3114141268 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaZeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 2)) + ((487869227714668 : ℚ) * (x 4)) + ((243876697327468 : ℚ) * (x 5)) + ((-(166948913217032 : ℚ)) * (x 6)) + ((6458172892 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaZeroCross.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]
def Predicate32 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 2)) + ((975733023046454 : ℚ) * (x 4)) + ((487747334274488 : ℚ) * (x 5)) + ((-(334018612459906 : ℚ)) * (x 6)) + ((6228282536 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.alphaZeroCross.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]
def Predicate33 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 2)) + ((975738449182170 : ℚ) * (x 4)) + ((487753391532136 : ℚ) * (x 5)) + ((-(333897824295486 : ℚ)) * (x 6)) + ((12916345784 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
