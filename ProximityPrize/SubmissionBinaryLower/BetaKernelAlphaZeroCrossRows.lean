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
def r4 : Row := ⟨(n (-32999) (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 3 z z))), .le⟩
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
def r19 : Row := ⟨(n 211413319 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n 0 (n (-160) z z) (n 1940 z z))), .lt⟩
def r20 : Row := ⟨(n 4 (n (-1) (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))) z), .le⟩
def r21 : Row := ⟨(n 4 (n (-1) z (n 0 z (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) z) z)), .le⟩
def r22 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 0 (n (-1) z z) z))), .le⟩
def r23 : Row := ⟨(n 2 (n (-1) (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 2 (n (-2) z z) z) (n 0 (n 2 z z) z)) (n 0 z (n 2 z z)))), .le⟩
def r24 : Row := ⟨(n 7 (n (-2) (n 0 (n 0 (n (-4) z z) z) z) (n 0 z (n 2 z z))) (n 0 (n 0 (n 2 (n (-4) z z) z) (n 1 (n 4 z z) z)) (n 0 z (n 4 z z)))), .le⟩
def r25 : Row := ⟨(n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n (-2) z z) z) (n 0 z (n (-4) z z)))), .le⟩
def r26 : Row := ⟨(n 1 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 z (n (-1) z z)) z)), .le⟩
def r27 : Row := ⟨(n 2 (n 0 z (n 0 (n (-1) z z) (n 0 (n 4 z z) z))) (n 0 (n 0 (n 1 z z) (n (-2) z z)) z)), .le⟩
def r28 : Row := ⟨(n 2 (n 0 (n 0 z (n 1 z z)) (n 0 z (n (-2) z z))) (n 0 (n 0 z (n (-2) z z)) z)), .le⟩
def r29 : Row := ⟨(n 216656194 (n 0 (n 0 (n (-160) z z) z) (n (-160) z z)) (n (-1) (n (-160) z z) (n 1940 z z))), .lt⟩
def r30 : Row := ⟨(n (-23877947191765590325652) (n 0 (n 0 (n 4708424560 z z) z) (n 5962028001004356 z z)) (n 4330922814895838 (n 11926129281111996 z z) (n (-3794857713416986) z z))), .le⟩
def r31 : Row := ⟨(n (-23877913270984148265738) (n 0 (n 0 (n 9102643680 z z) z) (n 5962031793057234 z z)) (n 4330922377470696 (n 11926132470788754 z z) (n (-3794681763687052) z z))), .le⟩
def r32 : Row := ⟨(n (-47755894359653189923270) (n 0 (n 0 (n 9416849120 z z) z) (n 11924055996046670 z z)) (n 8661845625460734 (n 23852258550297830 z z) (n (-7589715423039108) z z))), .le⟩
def r33 : Row := ⟨(n (-47755826518090305803442) (n 0 (n 0 (n 18205287360 z z) z) (n 11924063580152426 z z)) (n 8661844750610450 (n 23852264929651346 z z) (n (-7589363523579240) z z))), .le⟩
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
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,90),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(21,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(90,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active0 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active0 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active0 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case0
namespace case1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active1 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,90),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(21,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(90,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active1 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active1 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active1 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case1
namespace case2
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,90),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(21,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(90,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active2 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active2 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case2
namespace case3
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,90),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(21,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(90,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r21.form)]
private theorem b0w_scan : scanOk active3 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active3 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case3
namespace case4
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,20),(10,30),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(26,60)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(20,AlphaZeroCrossRowTable.r8.form),(30,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(60,AlphaZeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active4 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active4 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case4
namespace case5
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,20),(10,30),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(26,60)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(20,AlphaZeroCrossRowTable.r8.form),(30,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(60,AlphaZeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active5 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active5 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case5
namespace case6
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,20),(10,30),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(26,60)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(20,AlphaZeroCrossRowTable.r8.form),(30,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(60,AlphaZeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active6 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active6 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case6
namespace case7
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active7 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,20),(10,30),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(26,60)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(20,AlphaZeroCrossRowTable.r8.form),(30,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(60,AlphaZeroCrossRowTable.r26.form)]
private theorem b0w_scan : scanOk active7 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active7 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active7 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case7
namespace case8
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active8 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,60),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(27,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(60,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active8 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active8 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active8 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case8
namespace case9
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active9 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,60),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(27,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(60,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active9 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active9 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active9 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case9
namespace case10
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active10 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,60),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(27,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(60,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active10 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active10 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active10 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case10
namespace case11
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active11 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,60),(11,90),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(20,30),(27,15)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(60,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r20.form),(15,AlphaZeroCrossRowTable.r27.form)]
private theorem b0w_scan : scanOk active11 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active11 b0w b0wq 169280649 x hx h (by decide)
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active11 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case11
namespace case12
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active12 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,45),(11,90),(12,15),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(21,15),(28,30)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(45,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r21.form),(30,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active12 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active12 b0w b0wq 169280634 x hx h (by decide)
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active12 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case12
namespace case13
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active13 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(10,45),(11,90),(12,15),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(21,15),(28,30)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(45,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r21.form),(30,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active13 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active13 b0w b0wq 169280634 x hx h (by decide)
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active13 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case13
namespace case14
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active14 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,10),(11,180),(12,30),(13,120),(16,-60),(17,90),(18,10),(19,2),(23,30),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(10,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(30,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r23.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active14 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active14 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active14 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case14
namespace case15
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active15 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,40),(11,180),(12,15),(13,120),(16,-60),(17,90),(18,10),(19,2),(24,15),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(40,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r24.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active15 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active15 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active15 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case15
namespace case16
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active16 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,40),(11,195),(12,15),(13,30),(14,120),(15,30),(17,30),(18,10),(19,2),(22,15),(26,120),(28,45)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(40,AlphaZeroCrossRowTable.r8.form),(195,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(30,AlphaZeroCrossRowTable.r13.form),(120,AlphaZeroCrossRowTable.r14.form),(30,AlphaZeroCrossRowTable.r15.form),(30,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r22.form),(120,AlphaZeroCrossRowTable.r26.form),(45,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active16 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active16 b0w b0wq 338561268 x hx h (by decide)
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active16 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case16
namespace case17
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active17 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,40),(11,195),(12,15),(13,30),(14,120),(15,30),(17,30),(18,10),(19,2),(22,15),(26,120),(28,45)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(40,AlphaZeroCrossRowTable.r8.form),(195,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(30,AlphaZeroCrossRowTable.r13.form),(120,AlphaZeroCrossRowTable.r14.form),(30,AlphaZeroCrossRowTable.r15.form),(30,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r22.form),(120,AlphaZeroCrossRowTable.r26.form),(45,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active17 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active17 b0w b0wq 338561268 x hx h (by decide)
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active17 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case17
namespace case18
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active18 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,10),(11,180),(12,30),(13,120),(16,-60),(17,90),(18,10),(19,2),(23,30),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(10,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(30,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r23.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active18 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active18 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active18 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case18
namespace case19
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active19 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,40),(11,180),(12,15),(13,120),(16,-60),(17,90),(18,10),(19,2),(24,15),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(40,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r24.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active19 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active19 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active19 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case19
namespace case20
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active20 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,15),(11,90),(12,15),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(27,15),(28,30)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(15,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r27.form),(30,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active20 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active20 b0w b0wq 169280634 x hx h (by decide)
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active20 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case20
namespace case21
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active21 i = true → Holds x i
private def b0w : Weights := [(2,2780),(4,160),(6,-160),(7,230),(8,5),(9,15),(10,15),(11,90),(12,15),(13,15),(14,60),(15,15),(17,15),(18,5),(19,1),(27,15),(28,30)]
private def b0wq : List (ℤ × Form) := [(2780,AlphaZeroCrossRowTable.r2.form),(160,AlphaZeroCrossRowTable.r4.form),(-160,AlphaZeroCrossRowTable.r6.form),(230,AlphaZeroCrossRowTable.r7.form),(5,AlphaZeroCrossRowTable.r8.form),(15,AlphaZeroCrossRowTable.r9.form),(15,AlphaZeroCrossRowTable.r10.form),(90,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(15,AlphaZeroCrossRowTable.r13.form),(60,AlphaZeroCrossRowTable.r14.form),(15,AlphaZeroCrossRowTable.r15.form),(15,AlphaZeroCrossRowTable.r17.form),(5,AlphaZeroCrossRowTable.r18.form),(1,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r27.form),(30,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active21 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active21 b0w b0wq 169280634 x hx h (by decide)
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active21 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case21
namespace case22
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active22 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,10),(11,180),(12,30),(13,120),(16,-60),(17,90),(18,10),(19,2),(23,30),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(10,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(30,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(30,AlphaZeroCrossRowTable.r23.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active22 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active22 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active22 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case22
namespace case23
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active23 i = true → Holds x i
private def b0w : Weights := [(2,5560),(4,320),(6,-320),(7,460),(8,40),(11,180),(12,15),(13,120),(16,-60),(17,90),(18,10),(19,2),(24,15),(25,15),(28,105)]
private def b0wq : List (ℤ × Form) := [(5560,AlphaZeroCrossRowTable.r2.form),(320,AlphaZeroCrossRowTable.r4.form),(-320,AlphaZeroCrossRowTable.r6.form),(460,AlphaZeroCrossRowTable.r7.form),(40,AlphaZeroCrossRowTable.r8.form),(180,AlphaZeroCrossRowTable.r11.form),(15,AlphaZeroCrossRowTable.r12.form),(120,AlphaZeroCrossRowTable.r13.form),(-60,AlphaZeroCrossRowTable.r16.form),(90,AlphaZeroCrossRowTable.r17.form),(10,AlphaZeroCrossRowTable.r18.form),(2,AlphaZeroCrossRowTable.r19.form),(15,AlphaZeroCrossRowTable.r24.form),(15,AlphaZeroCrossRowTable.r25.form),(105,AlphaZeroCrossRowTable.r28.form)]
private theorem b0w_scan : scanOk active23 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active23 b0w b0wq 338561298 x hx h (by decide)
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active23 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case23
namespace case24
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active24 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,1422),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(21,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(1422,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active24 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active24 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active24 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case24
namespace case25
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active25 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,1422),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(21,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(1422,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active25 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active25 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active25 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case25
namespace case26
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active26 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,1422),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(21,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(1422,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active26 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active26 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active26 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case26
namespace case27
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active27 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,1422),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(21,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(1422,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r21.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active27 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active27 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active27 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case27
namespace case28
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active28 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,316),(10,474),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(26,948),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(316,AlphaZeroCrossRowTable.r8.form),(474,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(948,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active28 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active28 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active28 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case28
namespace case29
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active29 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,316),(10,474),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(26,948),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(316,AlphaZeroCrossRowTable.r8.form),(474,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(948,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active29 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active29 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active29 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case29
namespace case30
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active30 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,316),(10,474),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(26,948),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(316,AlphaZeroCrossRowTable.r8.form),(474,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(948,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active30 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active30 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active30 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case30
namespace case31
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active31 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,316),(10,474),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(26,948),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(316,AlphaZeroCrossRowTable.r8.form),(474,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(948,AlphaZeroCrossRowTable.r26.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active31 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active31 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active31 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case31
namespace case32
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active32 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,948),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(27,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(948,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active32 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active32 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active32 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case32
namespace case33
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active33 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,948),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(27,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(948,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active33 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active33 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active33 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case33
namespace case34
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active34 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,948),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(27,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(948,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active34 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active34 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active34 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case34
namespace case35
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active35 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,948),(11,1422),(13,237),(14,948),(15,237),(17,237),(18,79),(20,474),(27,237),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(948,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r20.form),(237,AlphaZeroCrossRowTable.r27.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active35 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active35 b0w b0wq 2708920582 x hx h (by decide)
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active35 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case35
namespace case36
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active36 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,711),(11,1422),(12,237),(13,237),(14,948),(15,237),(17,237),(18,79),(21,237),(28,474),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(711,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r21.form),(474,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active36 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active36 b0w b0wq 2708920345 x hx h (by decide)
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active36 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case36
namespace case37
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active37 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(10,711),(11,1422),(12,237),(13,237),(14,948),(15,237),(17,237),(18,79),(21,237),(28,474),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(711,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r21.form),(474,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active37 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active37 b0w b0wq 2708920345 x hx h (by decide)
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active37 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case37
namespace case38
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active38 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,158),(11,2844),(12,474),(13,1896),(16,-948),(17,1422),(18,158),(23,474),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(158,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(474,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r23.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active38 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active38 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active38 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case38
namespace case39
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active39 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,632),(11,2844),(12,237),(13,1896),(16,-948),(17,1422),(18,158),(24,237),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(632,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r24.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active39 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active39 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active39 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case39
namespace case40
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active40 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,632),(11,3081),(12,237),(13,474),(14,1896),(15,474),(17,474),(18,158),(22,237),(26,1896),(28,711),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(632,AlphaZeroCrossRowTable.r8.form),(3081,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(474,AlphaZeroCrossRowTable.r13.form),(1896,AlphaZeroCrossRowTable.r14.form),(474,AlphaZeroCrossRowTable.r15.form),(474,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r22.form),(1896,AlphaZeroCrossRowTable.r26.form),(711,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active40 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active40 b0w b0wq 5417840690 x hx h (by decide)
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active40 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case40
namespace case41
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active41 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,632),(11,3081),(12,237),(13,474),(14,1896),(15,474),(17,474),(18,158),(22,237),(26,1896),(28,711),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(632,AlphaZeroCrossRowTable.r8.form),(3081,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(474,AlphaZeroCrossRowTable.r13.form),(1896,AlphaZeroCrossRowTable.r14.form),(474,AlphaZeroCrossRowTable.r15.form),(474,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r22.form),(1896,AlphaZeroCrossRowTable.r26.form),(711,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active41 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active41 b0w b0wq 5417840690 x hx h (by decide)
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active41 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case41
namespace case42
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active42 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,158),(11,2844),(12,474),(13,1896),(16,-948),(17,1422),(18,158),(23,474),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(158,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(474,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r23.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active42 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active42 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active42 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case42
namespace case43
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active43 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,632),(11,2844),(12,237),(13,1896),(16,-948),(17,1422),(18,158),(24,237),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(632,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r24.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active43 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active43 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active43 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case43
namespace case44
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active44 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,237),(11,1422),(12,237),(13,237),(14,948),(15,237),(17,237),(18,79),(27,237),(28,474),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(237,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r27.form),(474,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active44 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active44 b0w b0wq 2708920345 x hx h (by decide)
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active44 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case44
namespace case45
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active45 i = true → Holds x i
private def b0w : Weights := [(2,44408),(4,2560),(5,16),(6,-2560),(7,3650),(8,79),(9,237),(10,237),(11,1422),(12,237),(13,237),(14,948),(15,237),(17,237),(18,79),(27,237),(28,474),(29,16)]
private def b0wq : List (ℤ × Form) := [(44408,AlphaZeroCrossRowTable.r2.form),(2560,AlphaZeroCrossRowTable.r4.form),(16,AlphaZeroCrossRowTable.r5.form),(-2560,AlphaZeroCrossRowTable.r6.form),(3650,AlphaZeroCrossRowTable.r7.form),(79,AlphaZeroCrossRowTable.r8.form),(237,AlphaZeroCrossRowTable.r9.form),(237,AlphaZeroCrossRowTable.r10.form),(1422,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(237,AlphaZeroCrossRowTable.r13.form),(948,AlphaZeroCrossRowTable.r14.form),(237,AlphaZeroCrossRowTable.r15.form),(237,AlphaZeroCrossRowTable.r17.form),(79,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r27.form),(474,AlphaZeroCrossRowTable.r28.form),(16,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active45 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active45 b0w b0wq 2708920345 x hx h (by decide)
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active45 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case45
namespace case46
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active46 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,158),(11,2844),(12,474),(13,1896),(16,-948),(17,1422),(18,158),(23,474),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(158,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(474,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(474,AlphaZeroCrossRowTable.r23.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active46 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active46 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active46 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case46
namespace case47
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active47 i = true → Holds x i
private def b0w : Weights := [(2,88816),(4,5120),(5,32),(6,-5120),(7,7300),(8,632),(11,2844),(12,237),(13,1896),(16,-948),(17,1422),(18,158),(24,237),(25,237),(28,1659),(29,32)]
private def b0wq : List (ℤ × Form) := [(88816,AlphaZeroCrossRowTable.r2.form),(5120,AlphaZeroCrossRowTable.r4.form),(32,AlphaZeroCrossRowTable.r5.form),(-5120,AlphaZeroCrossRowTable.r6.form),(7300,AlphaZeroCrossRowTable.r7.form),(632,AlphaZeroCrossRowTable.r8.form),(2844,AlphaZeroCrossRowTable.r11.form),(237,AlphaZeroCrossRowTable.r12.form),(1896,AlphaZeroCrossRowTable.r13.form),(-948,AlphaZeroCrossRowTable.r16.form),(1422,AlphaZeroCrossRowTable.r17.form),(158,AlphaZeroCrossRowTable.r18.form),(237,AlphaZeroCrossRowTable.r24.form),(237,AlphaZeroCrossRowTable.r25.form),(1659,AlphaZeroCrossRowTable.r28.form),(32,AlphaZeroCrossRowTable.r29.form)]
private theorem b0w_scan : scanOk active47 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active47 b0w b0wq 5417841164 x hx h (by decide)
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active47 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case47
namespace case48
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active48 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,38978305334062542),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(21,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(38978305334062542,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active48 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active48 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active48 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case48
namespace case49
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active49 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,38978305334062542),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(21,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(38978305334062542,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active49 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active49 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active49 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case49
namespace case50
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active50 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,38978305334062542),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(21,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(38978305334062542,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active50 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active50 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active50 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case50
namespace case51
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active51 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,38978305334062542),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(21,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(38978305334062542,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active51 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active51 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active51 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case51
namespace case52
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active52 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,8661845629791676),(10,12992768444687514),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(26,25985536889375028),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(8661845629791676,AlphaZeroCrossRowTable.r8.form),(12992768444687514,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(25985536889375028,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active52 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active52 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active52 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case52
namespace case53
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active53 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,8661845629791676),(10,12992768444687514),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(26,25985536889375028),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(8661845629791676,AlphaZeroCrossRowTable.r8.form),(12992768444687514,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(25985536889375028,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active53 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active53 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active53 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case53
namespace case54
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active54 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,8661845629791676),(10,12992768444687514),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(26,25985536889375028),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(8661845629791676,AlphaZeroCrossRowTable.r8.form),(12992768444687514,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(25985536889375028,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active54 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active54 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active54 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case54
namespace case55
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active55 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,8661845629791676),(10,12992768444687514),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(26,25985536889375028),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(8661845629791676,AlphaZeroCrossRowTable.r8.form),(12992768444687514,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(25985536889375028,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active55 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active55 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active55 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case55
namespace case56
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active56 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,25985536889375028),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(27,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(25985536889375028,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active56 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active56 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active56 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case56
namespace case57
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active57 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,25985536889375028),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(27,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(25985536889375028,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active57 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active57 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active57 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case57
namespace case58
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active58 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,25985536889375028),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(27,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(25985536889375028,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active58 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active58 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active58 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case58
namespace case59
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active59 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,25985536889375028),(11,38978305334062542),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(20,12992768444687514),(27,6496384222343757),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(25985536889375028,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r20.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active59 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active59 b0w b0wq 304398077998710751402 x hx h (by decide)
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active59 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case59
namespace case60
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active60 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,19489152667031271),(11,38978305334062542),(12,6496384222343757),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(21,6496384222343757),(28,12992768444687514),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(19489152667031271,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(12992768444687514,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active60 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active60 b0w b0wq 304391581614488407645 x hx h (by decide)
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active60 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case60
namespace case61
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active61 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(10,19489152667031271),(11,38978305334062542),(12,6496384222343757),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(21,6496384222343757),(28,12992768444687514),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(19489152667031271,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r21.form),(12992768444687514,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active61 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active61 b0w b0wq 304391581614488407645 x hx h (by decide)
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active61 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case61
namespace case62
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active62 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,4330922814895838),(11,77956610668125084),(12,12992768444687514),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(23,12992768444687514),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(4330922814895838,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(12992768444687514,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r23.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active62 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active62 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active62 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case62
namespace case63
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active63 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,17323691259583352),(11,77956610668125084),(12,6496384222343757),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(24,6496384222343757),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(17323691259583352,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r24.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active63 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active63 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active63 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case63
namespace case64
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active64 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,17323691259583352),(11,84452994890468841),(12,6496384222343757),(13,12992768444687514),(14,51971073778750056),(15,12992768444687514),(17,12992768444687514),(18,4330922814895838),(22,6496384222343757),(26,51971073778750056),(28,19489152667031271),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(17323691259583352,AlphaZeroCrossRowTable.r8.form),(84452994890468841,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(12992768444687514,AlphaZeroCrossRowTable.r13.form),(51971073778750056,AlphaZeroCrossRowTable.r14.form),(12992768444687514,AlphaZeroCrossRowTable.r15.form),(12992768444687514,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r22.form),(51971073778750056,AlphaZeroCrossRowTable.r26.form),(19489152667031271,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active64 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active64 b0w b0wq 608783163228976815290 x hx h (by decide)
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active64 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case64
namespace case65
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active65 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,17323691259583352),(11,84452994890468841),(12,6496384222343757),(13,12992768444687514),(14,51971073778750056),(15,12992768444687514),(17,12992768444687514),(18,4330922814895838),(22,6496384222343757),(26,51971073778750056),(28,19489152667031271),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(17323691259583352,AlphaZeroCrossRowTable.r8.form),(84452994890468841,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(12992768444687514,AlphaZeroCrossRowTable.r13.form),(51971073778750056,AlphaZeroCrossRowTable.r14.form),(12992768444687514,AlphaZeroCrossRowTable.r15.form),(12992768444687514,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r22.form),(51971073778750056,AlphaZeroCrossRowTable.r26.form),(19489152667031271,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active65 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active65 b0w b0wq 608783163228976815290 x hx h (by decide)
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active65 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case65
namespace case66
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active66 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,4330922814895838),(11,77956610668125084),(12,12992768444687514),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(23,12992768444687514),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(4330922814895838,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(12992768444687514,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r23.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active66 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active66 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active66 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case66
namespace case67
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active67 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,17323691259583352),(11,77956610668125084),(12,6496384222343757),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(24,6496384222343757),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(17323691259583352,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r24.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active67 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active67 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active67 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case67
namespace case68
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active68 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,6496384222343757),(11,38978305334062542),(12,6496384222343757),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(27,6496384222343757),(28,12992768444687514),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(6496384222343757,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(12992768444687514,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active68 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active68 b0w b0wq 304391581614488407645 x hx h (by decide)
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active68 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case68
namespace case69
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active69 i = true → Holds x i
private def b0w : Weights := [(0,144373289018700768),(1,7198959576225048),(2,68631493927659490),(3,108293764880),(5,-99611224742604274),(6,129927684446875140),(8,2165461407447919),(9,6496384222343757),(10,6496384222343757),(11,38978305334062542),(12,6496384222343757),(13,6496384222343757),(14,25985536889375028),(15,6496384222343757),(17,6496384222343757),(18,2165461407447919),(27,6496384222343757),(28,12992768444687514),(30,23)]
private def b0wq : List (ℤ × Form) := [(144373289018700768,AlphaZeroCrossRowTable.r0.form),(7198959576225048,AlphaZeroCrossRowTable.r1.form),(68631493927659490,AlphaZeroCrossRowTable.r2.form),(108293764880,AlphaZeroCrossRowTable.r3.form),(-99611224742604274,AlphaZeroCrossRowTable.r5.form),(129927684446875140,AlphaZeroCrossRowTable.r6.form),(2165461407447919,AlphaZeroCrossRowTable.r8.form),(6496384222343757,AlphaZeroCrossRowTable.r9.form),(6496384222343757,AlphaZeroCrossRowTable.r10.form),(38978305334062542,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(6496384222343757,AlphaZeroCrossRowTable.r13.form),(25985536889375028,AlphaZeroCrossRowTable.r14.form),(6496384222343757,AlphaZeroCrossRowTable.r15.form),(6496384222343757,AlphaZeroCrossRowTable.r17.form),(2165461407447919,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r27.form),(12992768444687514,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active69 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active69 b0w b0wq 304391581614488407645 x hx h (by decide)
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active69 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case69
namespace case70
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active70 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,4330922814895838),(11,77956610668125084),(12,12992768444687514),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(23,12992768444687514),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(4330922814895838,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(12992768444687514,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(12992768444687514,AlphaZeroCrossRowTable.r23.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active70 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active70 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active70 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case70
namespace case71
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active71 i = true → Holds x i
private def b0w : Weights := [(0,288746578037401536),(1,14397919152450096),(2,137262987855318980),(3,216587529760),(5,-199222449485208548),(6,259855368893750280),(8,17323691259583352),(11,77956610668125084),(12,6496384222343757),(13,51971073778750056),(16,-25985536889375028),(17,38978305334062542),(18,4330922814895838),(24,6496384222343757),(25,6496384222343757),(28,45474689556406299),(30,46)]
private def b0wq : List (ℤ × Form) := [(288746578037401536,AlphaZeroCrossRowTable.r0.form),(14397919152450096,AlphaZeroCrossRowTable.r1.form),(137262987855318980,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449485208548,AlphaZeroCrossRowTable.r5.form),(259855368893750280,AlphaZeroCrossRowTable.r6.form),(17323691259583352,AlphaZeroCrossRowTable.r8.form),(77956610668125084,AlphaZeroCrossRowTable.r11.form),(6496384222343757,AlphaZeroCrossRowTable.r12.form),(51971073778750056,AlphaZeroCrossRowTable.r13.form),(-25985536889375028,AlphaZeroCrossRowTable.r16.form),(38978305334062542,AlphaZeroCrossRowTable.r17.form),(4330922814895838,AlphaZeroCrossRowTable.r18.form),(6496384222343757,AlphaZeroCrossRowTable.r24.form),(6496384222343757,AlphaZeroCrossRowTable.r25.form),(45474689556406299,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r30.form)]
private theorem b0w_scan : scanOk active71 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active71 b0w b0wq 608796155997421502804 x hx h (by decide)
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active71 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case71
namespace case72
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active72 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,38978301397236264),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(21,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active72 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active72 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active72 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active72 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case72
namespace case73
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active73 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,38978301397236264),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(21,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active73 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active73 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active73 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active73 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case73
namespace case74
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active74 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,38978301397236264),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(21,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active74 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active74 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active74 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active74 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case74
namespace case75
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active75 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,38978301397236264),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(21,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active75 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active75 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active75 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active75 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case75
namespace case76
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active76 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(10,12992767132412088),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(26,25985534264824176),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(12992767132412088,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active76 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active76 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active76 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active76 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case76
namespace case77
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active77 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(10,12992767132412088),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(26,25985534264824176),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(12992767132412088,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active77 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active77 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active77 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active77 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case77
namespace case78
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active78 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(10,12992767132412088),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(26,25985534264824176),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(12992767132412088,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active78 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active78 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active78 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active78 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case78
namespace case79
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active79 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(10,12992767132412088),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(26,25985534264824176),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(12992767132412088,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active79 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active79 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active79 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active79 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case79
namespace case80
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active80 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,25985534264824176),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(27,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(25985534264824176,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active80 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active80 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active80 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active80 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case80
namespace case81
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active81 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,25985534264824176),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(27,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(25985534264824176,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active81 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active81 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active81 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active81 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case81
namespace case82
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active82 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,25985534264824176),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(27,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(25985534264824176,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active82 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active82 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active82 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active82 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case82
namespace case83
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active83 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,25985534264824176),(11,38978301397236264),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(20,12992767132412088),(27,6496383566206044),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(25985534264824176,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(12992767132412088,AlphaZeroCrossRowTable.r20.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active83 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active83 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active83 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active83 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case83
namespace case84
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active84 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,19489150698618132),(11,38978301397236264),(12,6496383566206044),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(21,6496383566206044),(28,12992767132412088),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(19489150698618132,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(12992767132412088,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active84 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active84 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active84 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active84 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case84
namespace case85
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active85 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(10,19489150698618132),(11,38978301397236264),(12,6496383566206044),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(21,6496383566206044),(28,12992767132412088),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(19489150698618132,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r21.form),(12992767132412088,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active85 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active85 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active85 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active85 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case85
namespace case86
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active86 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(11,38978301397236264),(12,6496383566206044),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(23,6496383566206044),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r23.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active86 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active86 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active86 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active86 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case86
namespace case87
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active87 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(11,38978301397236264),(12,3248191783103022),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(24,3248191783103022),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(3248191783103022,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(3248191783103022,AlphaZeroCrossRowTable.r24.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active87 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active87 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active87 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active87 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case87
namespace case88
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active88 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(11,42226493180339286),(12,3248191783103022),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(22,3248191783103022),(26,25985534264824176),(28,9744575349309066),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(42226493180339286,AlphaZeroCrossRowTable.r11.form),(3248191783103022,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(3248191783103022,AlphaZeroCrossRowTable.r22.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(9744575349309066,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active88 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active88 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active88 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active88 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case88
namespace case89
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active89 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(11,42226493180339286),(12,3248191783103022),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(22,3248191783103022),(26,25985534264824176),(28,9744575349309066),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(42226493180339286,AlphaZeroCrossRowTable.r11.form),(3248191783103022,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(3248191783103022,AlphaZeroCrossRowTable.r22.form),(25985534264824176,AlphaZeroCrossRowTable.r26.form),(9744575349309066,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active89 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active89 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active89 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active89 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case89
namespace case90
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active90 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(11,38978301397236264),(12,6496383566206044),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(23,6496383566206044),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r23.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active90 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active90 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active90 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active90 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case90
namespace case91
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active91 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(11,38978301397236264),(12,3248191783103022),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(24,3248191783103022),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(3248191783103022,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(3248191783103022,AlphaZeroCrossRowTable.r24.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active91 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active91 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active91 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active91 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case91
namespace case92
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active92 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,6496383566206044),(11,38978301397236264),(12,6496383566206044),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(27,6496383566206044),(28,12992767132412088),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(6496383566206044,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(12992767132412088,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active92 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active92 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active92 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active92 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case92
namespace case93
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active93 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(9,6496383566206044),(10,6496383566206044),(11,38978301397236264),(12,6496383566206044),(13,6496383566206044),(14,25985534264824176),(15,6496383566206044),(17,6496383566206044),(18,2165461188735348),(27,6496383566206044),(28,12992767132412088),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(6496383566206044,AlphaZeroCrossRowTable.r9.form),(6496383566206044,AlphaZeroCrossRowTable.r10.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(6496383566206044,AlphaZeroCrossRowTable.r13.form),(25985534264824176,AlphaZeroCrossRowTable.r14.form),(6496383566206044,AlphaZeroCrossRowTable.r15.form),(6496383566206044,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r27.form),(12992767132412088,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active93 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active93 b0w b0wq 305116260126929376198 x hx h (by decide)
    (scan_valid_pairs rows active93 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active93 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case93
namespace case94
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active94 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,2165461188735348),(11,38978301397236264),(12,6496383566206044),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(23,6496383566206044),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(2165461188735348,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(6496383566206044,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(6496383566206044,AlphaZeroCrossRowTable.r23.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active94 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active94 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active94 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active94 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case94
namespace case95
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active95 i = true → Holds x i
private def b0w : Weights := [(0,144373375504020462),(1,7199059916195502),(2,68635525024142860),(3,209360804640),(5,-99611214681826008),(6,129927671324120880),(8,8661844754941392),(11,38978301397236264),(12,3248191783103022),(13,25985534264824176),(16,-12992767132412088),(17,19489150698618132),(18,2165461188735348),(24,3248191783103022),(25,3248191783103022),(28,22737342481721154),(31,23)]
private def b0wq : List (ℤ × Form) := [(144373375504020462,AlphaZeroCrossRowTable.r0.form),(7199059916195502,AlphaZeroCrossRowTable.r1.form),(68635525024142860,AlphaZeroCrossRowTable.r2.form),(209360804640,AlphaZeroCrossRowTable.r3.form),(-99611214681826008,AlphaZeroCrossRowTable.r5.form),(129927671324120880,AlphaZeroCrossRowTable.r6.form),(8661844754941392,AlphaZeroCrossRowTable.r8.form),(38978301397236264,AlphaZeroCrossRowTable.r11.form),(3248191783103022,AlphaZeroCrossRowTable.r12.form),(25985534264824176,AlphaZeroCrossRowTable.r13.form),(-12992767132412088,AlphaZeroCrossRowTable.r16.form),(19489150698618132,AlphaZeroCrossRowTable.r17.form),(2165461188735348,AlphaZeroCrossRowTable.r18.form),(3248191783103022,AlphaZeroCrossRowTable.r24.form),(3248191783103022,AlphaZeroCrossRowTable.r25.form),(22737342481721154,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r31.form)]
private theorem b0w_scan : scanOk active95 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active95 b0w b0wq 305122756510495582242 x hx h (by decide)
    (scan_valid_pairs rows active95 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active95 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case95
namespace case96
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active96 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,77956610629146606),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(21,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(77956610629146606,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active96 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active96 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active96 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active96 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case96
namespace case97
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active97 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,77956610629146606),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(21,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(77956610629146606,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active97 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active97 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active97 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active97 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case97
namespace case98
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active98 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,77956610629146606),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(21,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(77956610629146606,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active98 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active98 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active98 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active98 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case98
namespace case99
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active99 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,77956610629146606),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(21,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(77956610629146606,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active99 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active99 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active99 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active99 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case99
namespace case100
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active100 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,17323691250921468),(10,25985536876382202),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(26,51971073752764404),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(17323691250921468,AlphaZeroCrossRowTable.r8.form),(25985536876382202,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(51971073752764404,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active100 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active100 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active100 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active100 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case100
namespace case101
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active101 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,17323691250921468),(10,25985536876382202),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(26,51971073752764404),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(17323691250921468,AlphaZeroCrossRowTable.r8.form),(25985536876382202,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(51971073752764404,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active101 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active101 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active101 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active101 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case101
namespace case102
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active102 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,17323691250921468),(10,25985536876382202),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(26,51971073752764404),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(17323691250921468,AlphaZeroCrossRowTable.r8.form),(25985536876382202,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(51971073752764404,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active102 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active102 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active102 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active102 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case102
namespace case103
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active103 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,17323691250921468),(10,25985536876382202),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(26,51971073752764404),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(17323691250921468,AlphaZeroCrossRowTable.r8.form),(25985536876382202,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(51971073752764404,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active103 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active103 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active103 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active103 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case103
namespace case104
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active104 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,51971073752764404),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(27,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(51971073752764404,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active104 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active104 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active104 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active104 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case104
namespace case105
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active105 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,51971073752764404),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(27,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(51971073752764404,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active105 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active105 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active105 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active105 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case105
namespace case106
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active106 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,51971073752764404),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(27,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(51971073752764404,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active106 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active106 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active106 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active106 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case106
namespace case107
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active107 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,51971073752764404),(11,77956610629146606),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(20,25985536876382202),(27,12992768438191101),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(51971073752764404,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r20.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active107 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active107 b0w b0wq 608796155691590598604 x hx h (by decide)
    (scan_valid_pairs rows active107 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active107 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case107
namespace case108
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active108 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,38978305314573303),(11,77956610629146606),(12,12992768438191101),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(21,12992768438191101),(28,25985536876382202),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(38978305314573303,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(25985536876382202,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active108 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active108 b0w b0wq 608783162923152407503 x hx h (by decide)
    (scan_valid_pairs rows active108 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active108 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case108
namespace case109
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active109 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(10,38978305314573303),(11,77956610629146606),(12,12992768438191101),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(21,12992768438191101),(28,25985536876382202),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(38978305314573303,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r21.form),(25985536876382202,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active109 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active109 b0w b0wq 608783162923152407503 x hx h (by decide)
    (scan_valid_pairs rows active109 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active109 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case109
namespace case110
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active110 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,8661845625460734),(11,155913221258293212),(12,25985536876382202),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(23,25985536876382202),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(8661845625460734,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(25985536876382202,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r23.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active110 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active110 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active110 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active110 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case110
namespace case111
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active111 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,34647382501842936),(11,155913221258293212),(12,12992768438191101),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(24,12992768438191101),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(34647382501842936,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r24.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active111 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active111 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active111 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active111 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case111
namespace case112
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active112 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,34647382501842936),(11,168905989696484313),(12,12992768438191101),(13,25985536876382202),(14,103942147505528808),(15,25985536876382202),(17,25985536876382202),(18,8661845625460734),(22,12992768438191101),(26,103942147505528808),(28,38978305314573303),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(34647382501842936,AlphaZeroCrossRowTable.r8.form),(168905989696484313,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(25985536876382202,AlphaZeroCrossRowTable.r13.form),(103942147505528808,AlphaZeroCrossRowTable.r14.form),(25985536876382202,AlphaZeroCrossRowTable.r15.form),(25985536876382202,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r22.form),(103942147505528808,AlphaZeroCrossRowTable.r26.form),(38978305314573303,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active112 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active112 b0w b0wq 1217566325846304815006 x hx h (by decide)
    (scan_valid_pairs rows active112 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active112 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case112
namespace case113
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active113 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,34647382501842936),(11,168905989696484313),(12,12992768438191101),(13,25985536876382202),(14,103942147505528808),(15,25985536876382202),(17,25985536876382202),(18,8661845625460734),(22,12992768438191101),(26,103942147505528808),(28,38978305314573303),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(34647382501842936,AlphaZeroCrossRowTable.r8.form),(168905989696484313,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(25985536876382202,AlphaZeroCrossRowTable.r13.form),(103942147505528808,AlphaZeroCrossRowTable.r14.form),(25985536876382202,AlphaZeroCrossRowTable.r15.form),(25985536876382202,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r22.form),(103942147505528808,AlphaZeroCrossRowTable.r26.form),(38978305314573303,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active113 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active113 b0w b0wq 1217566325846304815006 x hx h (by decide)
    (scan_valid_pairs rows active113 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active113 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case113
namespace case114
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active114 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,8661845625460734),(11,155913221258293212),(12,25985536876382202),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(23,25985536876382202),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(8661845625460734,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(25985536876382202,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r23.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active114 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active114 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active114 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active114 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case114
namespace case115
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active115 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,34647382501842936),(11,155913221258293212),(12,12992768438191101),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(24,12992768438191101),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(34647382501842936,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r24.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active115 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active115 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active115 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active115 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case115
namespace case116
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active116 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,12992768438191101),(11,77956610629146606),(12,12992768438191101),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(27,12992768438191101),(28,25985536876382202),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(12992768438191101,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(25985536876382202,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active116 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active116 b0w b0wq 608783162923152407503 x hx h (by decide)
    (scan_valid_pairs rows active116 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active116 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case116
namespace case117
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active117 i = true → Holds x i
private def b0w : Weights := [(0,288746577893028070),(1,14397919145251390),(2,137262987786686940),(3,216587529760),(5,-199222449385596882),(6,259855368763822020),(8,4330922812730367),(9,12992768438191101),(10,12992768438191101),(11,77956610629146606),(12,12992768438191101),(13,12992768438191101),(14,51971073752764404),(15,12992768438191101),(17,12992768438191101),(18,4330922812730367),(27,12992768438191101),(28,25985536876382202),(32,23)]
private def b0wq : List (ℤ × Form) := [(288746577893028070,AlphaZeroCrossRowTable.r0.form),(14397919145251390,AlphaZeroCrossRowTable.r1.form),(137262987786686940,AlphaZeroCrossRowTable.r2.form),(216587529760,AlphaZeroCrossRowTable.r3.form),(-199222449385596882,AlphaZeroCrossRowTable.r5.form),(259855368763822020,AlphaZeroCrossRowTable.r6.form),(4330922812730367,AlphaZeroCrossRowTable.r8.form),(12992768438191101,AlphaZeroCrossRowTable.r9.form),(12992768438191101,AlphaZeroCrossRowTable.r10.form),(77956610629146606,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(12992768438191101,AlphaZeroCrossRowTable.r13.form),(51971073752764404,AlphaZeroCrossRowTable.r14.form),(12992768438191101,AlphaZeroCrossRowTable.r15.form),(12992768438191101,AlphaZeroCrossRowTable.r17.form),(4330922812730367,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r27.form),(25985536876382202,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active117 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active117 b0w b0wq 608783162923152407503 x hx h (by decide)
    (scan_valid_pairs rows active117 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active117 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case117
namespace case118
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active118 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,8661845625460734),(11,155913221258293212),(12,25985536876382202),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(23,25985536876382202),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(8661845625460734,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(25985536876382202,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(25985536876382202,AlphaZeroCrossRowTable.r23.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active118 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active118 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active118 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active118 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case118
namespace case119
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active119 i = true → Holds x i
private def b0w : Weights := [(0,577493155786056140),(1,28795838290502780),(2,274525975573373880),(3,433175059520),(5,-398444898771193764),(6,519710737527644040),(8,34647382501842936),(11,155913221258293212),(12,12992768438191101),(13,103942147505528808),(16,-51971073752764404),(17,77956610629146606),(18,8661845625460734),(24,12992768438191101),(25,12992768438191101),(28,90949379067337707),(32,46)]
private def b0wq : List (ℤ × Form) := [(577493155786056140,AlphaZeroCrossRowTable.r0.form),(28795838290502780,AlphaZeroCrossRowTable.r1.form),(274525975573373880,AlphaZeroCrossRowTable.r2.form),(433175059520,AlphaZeroCrossRowTable.r3.form),(-398444898771193764,AlphaZeroCrossRowTable.r5.form),(519710737527644040,AlphaZeroCrossRowTable.r6.form),(34647382501842936,AlphaZeroCrossRowTable.r8.form),(155913221258293212,AlphaZeroCrossRowTable.r11.form),(12992768438191101,AlphaZeroCrossRowTable.r12.form),(103942147505528808,AlphaZeroCrossRowTable.r13.form),(-51971073752764404,AlphaZeroCrossRowTable.r16.form),(77956610629146606,AlphaZeroCrossRowTable.r17.form),(8661845625460734,AlphaZeroCrossRowTable.r18.form),(12992768438191101,AlphaZeroCrossRowTable.r24.form),(12992768438191101,AlphaZeroCrossRowTable.r25.form),(90949379067337707,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r32.form)]
private theorem b0w_scan : scanOk active119 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active119 b0w b0wq 1217592311383181197208 x hx h (by decide)
    (scan_valid_pairs rows active119 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active119 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case119
namespace case120
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active120 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,77956602755494050),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(21,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(77956602755494050,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active120 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active120 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active120 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active120 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case120
namespace case121
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active121 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,77956602755494050),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(21,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(77956602755494050,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active121 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active121 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active121 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active121 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case121
namespace case122
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active122 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,77956602755494050),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(21,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(77956602755494050,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active122 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active122 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active122 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active122 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case122
namespace case123
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active123 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,77956602755494050),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(21,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(77956602755494050,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active123 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active123 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active123 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active123 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case123
namespace case124
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active124 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,17323689501220900),(10,25985534251831350),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(26,51971068503662700),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(17323689501220900,AlphaZeroCrossRowTable.r8.form),(25985534251831350,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(51971068503662700,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active124 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active124 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active124 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active124 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case124
namespace case125
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active125 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,17323689501220900),(10,25985534251831350),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(26,51971068503662700),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(17323689501220900,AlphaZeroCrossRowTable.r8.form),(25985534251831350,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(51971068503662700,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active125 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active125 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active125 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active125 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case125
namespace case126
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active126 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,17323689501220900),(10,25985534251831350),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(26,51971068503662700),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(17323689501220900,AlphaZeroCrossRowTable.r8.form),(25985534251831350,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(51971068503662700,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active126 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active126 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active126 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active126 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case126
namespace case127
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active127 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,17323689501220900),(10,25985534251831350),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(26,51971068503662700),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(17323689501220900,AlphaZeroCrossRowTable.r8.form),(25985534251831350,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(51971068503662700,AlphaZeroCrossRowTable.r26.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active127 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active127 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active127 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active127 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case127
namespace case128
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active128 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,51971068503662700),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(27,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(51971068503662700,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active128 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active128 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active128 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active128 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case128
namespace case129
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active129 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,51971068503662700),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(27,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(51971068503662700,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active129 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active129 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active129 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active129 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case129
namespace case130
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active130 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,51971068503662700),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(27,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(51971068503662700,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active130 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active130 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active130 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active130 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case130
namespace case131
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active131 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,51971068503662700),(11,77956602755494050),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(20,25985534251831350),(27,12992767125915675),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(51971068503662700,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r20.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active131 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active131 b0w b0wq 610245512715160260284 x hx h (by decide)
    (scan_valid_pairs rows active131 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active131 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case131
namespace case132
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active132 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,38978301377747025),(11,77956602755494050),(12,12992767125915675),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(21,12992767125915675),(28,25985534251831350),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(38978301377747025,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(25985534251831350,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active132 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active132 b0w b0wq 610232519948034344609 x hx h (by decide)
    (scan_valid_pairs rows active132 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active132 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case132
namespace case133
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active133 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(10,38978301377747025),(11,77956602755494050),(12,12992767125915675),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(21,12992767125915675),(28,25985534251831350),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(38978301377747025,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r21.form),(25985534251831350,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active133 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active133 b0w b0wq 610232519948034344609 x hx h (by decide)
    (scan_valid_pairs rows active133 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active133 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case133
namespace case134
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active134 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,8661844750610450),(11,155913205510988100),(12,25985534251831350),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(23,25985534251831350),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(8661844750610450,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(25985534251831350,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r23.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active134 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active134 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active134 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active134 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case134
namespace case135
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active135 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,34647379002441800),(11,155913205510988100),(12,12992767125915675),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(24,12992767125915675),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(34647379002441800,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r24.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active135 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active135 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active135 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active135 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case135
namespace case136
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active136 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,34647379002441800),(11,168905972636903775),(12,12992767125915675),(13,25985534251831350),(14,103942137007325400),(15,25985534251831350),(17,25985534251831350),(18,8661844750610450),(22,12992767125915675),(26,103942137007325400),(28,38978301377747025),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(34647379002441800,AlphaZeroCrossRowTable.r8.form),(168905972636903775,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(25985534251831350,AlphaZeroCrossRowTable.r13.form),(103942137007325400,AlphaZeroCrossRowTable.r14.form),(25985534251831350,AlphaZeroCrossRowTable.r15.form),(25985534251831350,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r22.form),(103942137007325400,AlphaZeroCrossRowTable.r26.form),(38978301377747025,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active136 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active136 b0w b0wq 1220465039896068689218 x hx h (by decide)
    (scan_valid_pairs rows active136 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active136 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case136
namespace case137
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active137 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,34647379002441800),(11,168905972636903775),(12,12992767125915675),(13,25985534251831350),(14,103942137007325400),(15,25985534251831350),(17,25985534251831350),(18,8661844750610450),(22,12992767125915675),(26,103942137007325400),(28,38978301377747025),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(34647379002441800,AlphaZeroCrossRowTable.r8.form),(168905972636903775,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(25985534251831350,AlphaZeroCrossRowTable.r13.form),(103942137007325400,AlphaZeroCrossRowTable.r14.form),(25985534251831350,AlphaZeroCrossRowTable.r15.form),(25985534251831350,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r22.form),(103942137007325400,AlphaZeroCrossRowTable.r26.form),(38978301377747025,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active137 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active137 b0w b0wq 1220465039896068689218 x hx h (by decide)
    (scan_valid_pairs rows active137 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active137 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case137
namespace case138
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active138 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,8661844750610450),(11,155913205510988100),(12,25985534251831350),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(23,25985534251831350),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(8661844750610450,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(25985534251831350,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r23.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active138 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active138 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active138 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active138 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case138
namespace case139
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active139 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,34647379002441800),(11,155913205510988100),(12,12992767125915675),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(24,12992767125915675),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(34647379002441800,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r24.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active139 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active139 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active139 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active139 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case139
namespace case140
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active140 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,12992767125915675),(11,77956602755494050),(12,12992767125915675),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(27,12992767125915675),(28,25985534251831350),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(12992767125915675,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(25985534251831350,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active140 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active140 b0w b0wq 610232519948034344609 x hx h (by decide)
    (scan_valid_pairs rows active140 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active140 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case140
namespace case141
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active141 i = true → Holds x i
private def b0w : Weights := [(0,288746750863667458),(1,14398119825192298),(2,137271049979653680),(3,418721609280),(5,-199222429264040350),(6,259855342518313500),(8,4330922375305225),(9,12992767125915675),(10,12992767125915675),(11,77956602755494050),(12,12992767125915675),(13,12992767125915675),(14,51971068503662700),(15,12992767125915675),(17,12992767125915675),(18,4330922375305225),(27,12992767125915675),(28,25985534251831350),(33,23)]
private def b0wq : List (ℤ × Form) := [(288746750863667458,AlphaZeroCrossRowTable.r0.form),(14398119825192298,AlphaZeroCrossRowTable.r1.form),(137271049979653680,AlphaZeroCrossRowTable.r2.form),(418721609280,AlphaZeroCrossRowTable.r3.form),(-199222429264040350,AlphaZeroCrossRowTable.r5.form),(259855342518313500,AlphaZeroCrossRowTable.r6.form),(4330922375305225,AlphaZeroCrossRowTable.r8.form),(12992767125915675,AlphaZeroCrossRowTable.r9.form),(12992767125915675,AlphaZeroCrossRowTable.r10.form),(77956602755494050,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(12992767125915675,AlphaZeroCrossRowTable.r13.form),(51971068503662700,AlphaZeroCrossRowTable.r14.form),(12992767125915675,AlphaZeroCrossRowTable.r15.form),(12992767125915675,AlphaZeroCrossRowTable.r17.form),(4330922375305225,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r27.form),(25985534251831350,AlphaZeroCrossRowTable.r28.form),(23,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active141 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active141 b0w b0wq 610232519948034344609 x hx h (by decide)
    (scan_valid_pairs rows active141 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active141 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case141
namespace case142
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active142 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,8661844750610450),(11,155913205510988100),(12,25985534251831350),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(23,25985534251831350),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(8661844750610450,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(25985534251831350,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(25985534251831350,AlphaZeroCrossRowTable.r23.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active142 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active142 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active142 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active142 b0w b0wq b0w_scan).2
    (by decide +kernel)
end case142
namespace case143
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active143 i = true → Holds x i
private def b0w : Weights := [(0,577493501727334916),(1,28796239650384596),(2,274542099959307360),(3,837443218560),(5,-398444858528080700),(6,519710685036627000),(8,34647379002441800),(11,155913205510988100),(12,12992767125915675),(13,103942137007325400),(16,-51971068503662700),(17,77956602755494050),(18,8661844750610450),(24,12992767125915675),(25,12992767125915675),(28,90949369881409725),(33,46)]
private def b0wq : List (ℤ × Form) := [(577493501727334916,AlphaZeroCrossRowTable.r0.form),(28796239650384596,AlphaZeroCrossRowTable.r1.form),(274542099959307360,AlphaZeroCrossRowTable.r2.form),(837443218560,AlphaZeroCrossRowTable.r3.form),(-398444858528080700,AlphaZeroCrossRowTable.r5.form),(519710685036627000,AlphaZeroCrossRowTable.r6.form),(34647379002441800,AlphaZeroCrossRowTable.r8.form),(155913205510988100,AlphaZeroCrossRowTable.r11.form),(12992767125915675,AlphaZeroCrossRowTable.r12.form),(103942137007325400,AlphaZeroCrossRowTable.r13.form),(-51971068503662700,AlphaZeroCrossRowTable.r16.form),(77956602755494050,AlphaZeroCrossRowTable.r17.form),(8661844750610450,AlphaZeroCrossRowTable.r18.form),(12992767125915675,AlphaZeroCrossRowTable.r24.form),(12992767125915675,AlphaZeroCrossRowTable.r25.form),(90949369881409725,AlphaZeroCrossRowTable.r28.form),(46,AlphaZeroCrossRowTable.r33.form)]
private theorem b0w_scan : scanOk active143 rows.toList 0 b0w b0wq = true := by decide +kernel
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active143 b0w b0wq 1220491025430320520568 x hx h (by decide)
    (scan_valid_pairs rows active143 b0w b0wq b0w_scan).1
    (scan_valid_pairs rows active143 b0w b0wq b0w_scan).2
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
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (32999 : ℚ))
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
def Predicate19 (x : ℕ → ℚ) : Prop := (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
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
def Predicate29 (x : ℕ → ℚ) : Prop := (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 4)) + ((-(160 : ℚ)) * (x 5)) + ((1940 : ℚ) * (x 6)) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.alphaZeroCross.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]
def Predicate30 (x : ℕ → ℚ) : Prop := (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2)) + ((11926129281111996 : ℚ) * (x 4)) + ((5962028001004356 : ℚ) * (x 5)) + ((-(3794857713416986 : ℚ)) * (x 6)) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.alphaZeroCross.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]
def Predicate31 (x : ℕ → ℚ) : Prop := (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2)) + ((11926132470788754 : ℚ) * (x 4)) + ((5962031793057234 : ℚ) * (x 5)) + ((-(3794681763687052 : ℚ)) * (x 6)) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.alphaZeroCross.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]
def Predicate32 (x : ℕ → ℚ) : Prop := (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2)) + ((23852258550297830 : ℚ) * (x 4)) + ((11924055996046670 : ℚ) * (x 5)) + ((-(7589715423039108 : ℚ)) * (x 6)) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.alphaZeroCross.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]
def Predicate33 (x : ℕ → ℚ) : Prop := (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2)) + ((23852264929651346 : ℚ) * (x 4)) + ((11924063580152426 : ℚ) * (x 5)) + ((-(7589363523579240 : ℚ)) * (x 6)) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
