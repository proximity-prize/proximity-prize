import ProximityPrize.SubmissionLower.Z6970NativeNearLightData
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Prefix6969MainCases.NativeLight2308
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks

open Research6969

private theorem head_2308 : (PhysicalWindow.Triangular head) 2351 2351 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2309 : (PhysicalWindow.Triangular head) 2352 2355 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2313 : (PhysicalWindow.Triangular head) 2356 2367 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2325 : (PhysicalWindow.Triangular head) 2368 2406 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2364 : (PhysicalWindow.Triangular head) 2407 2454 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem head_cover : PhysicalWindow.Cover (PhysicalWindow.Triangular head) 2454 2351 [2351, 2355, 2367, 2406, 2454] := by
  exact ⟨by decide, by decide, head_2308, by decide, by decide, head_2309, by decide, by decide, head_2313, by decide, by decide, head_2325, by decide, by decide, head_2364, rfl⟩

private theorem free_0 : TransitionSources.Free 2351 0 (bank2 1526) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2351 = 5756077562880 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2352 = 6126983529624 := by decide +kernel
  refine ⟨rank2 1526, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_1 : TransitionSources.Free 2351 10 (bank61 2550) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2351 = 91168920556066 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2352 = 99866726365920 := by decide +kernel
  refine ⟨rank61 2550, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_2 : TransitionSources.Free 2351 1 (bank8 1693) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2351 = 8396967834948 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2352 = 8959247500896 := by decide +kernel
  refine ⟨rank8 1693, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_3 : TransitionSources.Free 2351 8 (bank41 3006) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2351 = 66295687813282 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2352 = 71880669747456 := by decide +kernel
  refine ⟨rank41 3006, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_4 : TransitionSources.Free 2351 21 (bank113 3744) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2351 = 600672912334880 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2352 = 673061901347010 := by decide +kernel
  refine ⟨rank113 3744, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_5 : TransitionSources.Free 2351 8 (bank48 2495) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2351 = 57691141567488 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2352 = 62793870961536 := by decide +kernel
  refine ⟨rank48 2495, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_6 : TransitionSources.Free 2351 20 (bank73 5732) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2351 = 665776333385982 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2352 = 735798726048204 := by decide +kernel
  refine ⟨rank73 5732, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_7 : TransitionSources.Free 2351 41 (bank145 8026) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2351 = 5397344871821104 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2352 = 6137949256865358 := by decide +kernel
  refine ⟨rank145 8026, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_8 : TransitionSources.Free 2351 21 (bank74 6640) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2351 = 906514589247234 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2352 = 1001529683390403 := by decide +kernel
  refine ⟨rank74 6640, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_9 : TransitionSources.Free 2351 10 (bank42 4592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2351 = 157376833016997 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2352 = 170623485871509 := by decide +kernel
  refine ⟨rank42 4592, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_10 : TransitionSources.Free 2351 5 (bank32 2251) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2351 = 28919969141184 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2352 = 31193037988416 := by decide +kernel
  refine ⟨rank32 2251, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_11 : TransitionSources.Free 2351 25 (bank140 4025) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2351 = 1196265411302610 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2352 = 1354506276258531 := by decide +kernel
  refine ⟨rank140 4025, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_12 : TransitionSources.Free 2351 14 (bank85 2922) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2351 = 203483956241818 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2352 = 225169979537976 := by decide +kernel
  refine ⟨rank85 2922, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_13 : TransitionSources.Free 2351 41 (bank119 45346) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2351 = 97835048893416678 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2352 = 109979858453560302 := by decide +kernel
  refine ⟨rank119 45346, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_14 : TransitionSources.Free 2351 3 (bank23 1901) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2351 = 15744584563230 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2352 = 16910725274304 := by decide +kernel
  refine ⟨rank23 1901, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_15 : TransitionSources.Free 2351 65 (bank198 9892) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2351 = 28162888716246622 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2352 = 32732907878425911 := by decide +kernel
  refine ⟨rank198 9892, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_16 : TransitionSources.Free 2351 76 (bank180 68470) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2351 = 814327933730244570 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2352 = 939056352886803528 := by decide +kernel
  refine ⟨rank180 68470, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_17 : TransitionSources.Free 2351 2 (bank14 1832) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2351 = 11734281287664 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2352 = 12560145070473 := by decide +kernel
  refine ⟨rank14 1832, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_18 : TransitionSources.Free 2351 76 (bank212 10890) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2351 = 53152923618686900 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2352 = 62237910351505728 := by decide +kernel
  refine ⟨rank212 10890, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_19 : TransitionSources.Free 2351 76 (bank174 186283) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2351 = 5769036951346613980 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2352 = 6631243807520532480 := by decide +kernel
  refine ⟨rank174 186283, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

theorem sources : plan.Sources 2351 (Band.near).last Prefix6969Helper.helperBank 128616 2 1 257233 := by
  refine ⟨?_, rank154 9078, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, head_cover⟩⟩
  · intro i; fin_cases i
    · exact free_0
    · exact free_1
    · exact free_2
    · exact free_3
    · exact free_4
    · exact free_5
    · exact free_6
    · exact free_7
    · exact free_8
    · exact free_9
    · exact free_10
    · exact free_11
    · exact free_12
    · exact free_13
    · exact free_14
    · exact free_15
    · exact free_16
    · exact free_17
    · exact free_18
    · exact free_19
  · unfold HelperSource.WidthGuard; decide +kernel


end Lower6960.Prefix6969MainCases.NativeLight2308
