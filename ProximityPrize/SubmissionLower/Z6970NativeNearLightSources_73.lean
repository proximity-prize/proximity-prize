import ProximityPrize.SubmissionLower.Z6970NativeNearLightData_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Prefix6969MainCases.NativeLight2308
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks

open Research6969

private theorem head_2308 : (PhysicalWindow.Triangular head) 2372 2372 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2309 : (PhysicalWindow.Triangular head) 2373 2376 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2313 : (PhysicalWindow.Triangular head) 2377 2388 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2325 : (PhysicalWindow.Triangular head) 2389 2427 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2364 : (PhysicalWindow.Triangular head) 2428 2475 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem head_cover : PhysicalWindow.Cover (PhysicalWindow.Triangular head) 2475 2372 [2372, 2376, 2388, 2427, 2475] := by
  exact ⟨by decide, by decide, head_2308, by decide, by decide, head_2309, by decide, by decide, head_2313, by decide, by decide, head_2325, by decide, by decide, head_2364, rfl⟩

private theorem free_0 : TransitionSources.Free 2372 0 (bank2 1526) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2372 = 8158361402424 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2373 = 8529267369168 := by decide +kernel
  refine ⟨rank2 1526, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_1 : TransitionSources.Free 2372 10 (bank61 2550) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2372 = 124594143749080 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2373 = 133291949558934 := by decide +kernel
  refine ⟨rank61 2550, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_2 : TransitionSources.Free 2372 1 (bank8 1693) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2372 = 11867704458456 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2373 = 12429984124404 := by decide +kernel
  refine ⟨rank8 1693, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_3 : TransitionSources.Free 2372 8 (bank41 3006) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2372 = 92006442926296 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2373 = 97591424860470 := by decide +kernel
  refine ⟨rank41 3006, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_4 : TransitionSources.Free 2372 21 (bank113 3744) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2372 = 795912034902110 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2373 = 868301023914240 := by decide +kernel
  refine ⟨rank113 3744, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_5 : TransitionSources.Free 2372 8 (bank48 2495) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2372 = 79587694682496 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2373 = 84690424076544 := by decide +kernel
  refine ⟨rank48 2495, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_6 : TransitionSources.Free 2372 20 (bank73 5732) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2372 = 901343565793944 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2373 = 971365958456166 := by decide +kernel
  refine ⟨rank73 5732, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_7 : TransitionSources.Free 2372 41 (bank145 8026) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2372 = 7025541464663938 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2373 = 7766145849708192 := by decide +kernel
  refine ⟨rank145 8026, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_8 : TransitionSources.Free 2372 21 (bank74 6640) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2372 = 1227614960173983 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2373 = 1322630054317152 := by decide +kernel
  refine ⟨rank74 6640, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_9 : TransitionSources.Free 2372 10 (bank42 4592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2372 = 218482528326249 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2373 = 231729181180761 := by decide +kernel
  refine ⟨rank42 4592, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_10 : TransitionSources.Free 2372 5 (bank32 2251) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2372 = 40321248217056 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2373 = 42594317064288 := by decide +kernel
  refine ⟨rank32 2251, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_11 : TransitionSources.Free 2372 25 (bank140 4025) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2372 = 1560386702334801 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2373 = 1718627567290722 := by decide +kernel
  refine ⟨rank140 4025, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_12 : TransitionSources.Free 2372 14 (bank85 2922) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2372 = 273599425657636 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2373 = 295285448953794 := by decide +kernel
  refine ⟨rank85 2922, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_13 : TransitionSources.Free 2372 41 (bank119 45346) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2372 = 129506846766927582 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2373 = 141651656327071206 := by decide +kernel
  refine ⟨rank119 45346, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_14 : TransitionSources.Free 2372 3 (bank23 1901) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2372 = 22109406126684 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2373 = 23275546837758 := by decide +kernel
  refine ⟨rank23 1901, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_15 : TransitionSources.Free 2372 65 (bank198 9892) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2372 = 35516540983395901 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2373 = 40086560145575190 := by decide +kernel
  refine ⟨rank198 9892, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_16 : TransitionSources.Free 2372 76 (bank180 68470) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2372 = 1039414313217363408 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2373 = 1164142732373922366 := by decide +kernel
  refine ⟨rank180 68470, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_17 : TransitionSources.Free 2372 2 (bank14 1832) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2372 = 16559309280813 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2373 = 17385173063622 := by decide +kernel
  refine ⟨rank14 1832, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_18 : TransitionSources.Free 2372 76 (bank212 10890) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2372 = 66154082362667888 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2373 = 75239069095486716 := by decide +kernel
  refine ⟨rank212 10890, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_19 : TransitionSources.Free 2372 76 (bank174 186283) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2372 = 7398601135348189480 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2373 = 8260807991522107980 := by decide +kernel
  refine ⟨rank174 186283, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

theorem sources : plan.Sources 2372 (Band.near).last Prefix6969Helper.helperBank 128595 2 1 257191 := by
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
