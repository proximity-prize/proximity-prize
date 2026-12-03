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

private theorem head_2308 : (PhysicalWindow.Triangular head) 2330 2330 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2309 : (PhysicalWindow.Triangular head) 2331 2334 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2313 : (PhysicalWindow.Triangular head) 2335 2346 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2325 : (PhysicalWindow.Triangular head) 2347 2385 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2364 : (PhysicalWindow.Triangular head) 2386 2433 :=
  Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)

theorem head_cover : PhysicalWindow.Cover (PhysicalWindow.Triangular head) 2433 2330 [2330, 2334, 2346, 2385, 2433] := by
  exact ⟨by decide, by decide, head_2308, by decide, by decide, head_2309, by decide, by decide, head_2313, by decide, by decide, head_2325, by decide, by decide, head_2364, rfl⟩

private theorem free_0 : TransitionSources.Free 2330 0 (bank2 1526) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2330 = 2815119577128 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2331 = 3186025543872 := by decide +kernel
  refine ⟨rank2 1526, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_1 : TransitionSources.Free 2330 10 (bank61 2550) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2330 = 42820827481660 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2331 = 51518633291514 := by decide +kernel
  refine ⟨rank61 2550, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_2 : TransitionSources.Free 2330 1 (bank8 1693) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2330 = 4092517575300 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2331 = 4654797241248 := by decide +kernel
  refine ⟨rank8 1693, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_3 : TransitionSources.Free 2330 8 (bank41 3006) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2330 = 31427546149804 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2331 = 37012528083978 := by decide +kernel
  refine ⟨rank41 3006, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_4 : TransitionSources.Free 2330 21 (bank113 3744) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2330 = 272940825098900 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3744)) 2331 = 345329814111030 := by decide +kernel
  refine ⟨rank113 3744, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_5 : TransitionSources.Free 2330 8 (bank48 2495) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2330 = 27268512036480 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2331 = 32371241430528 := by decide +kernel
  refine ⟨rank48 2495, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_6 : TransitionSources.Free 2330 20 (bank73 5732) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2330 = 306718799628150 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2331 = 376741192290372 := by decide +kernel
  refine ⟨rank73 5732, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_7 : TransitionSources.Free 2330 41 (bank145 8026) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2330 = 2376698729669620 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8026)) 2331 = 3117303114713874 := by decide +kernel
  refine ⟨rank145 8026, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_8 : TransitionSources.Free 2330 21 (bank74 6640) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2330 = 417992557712505 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2331 = 513007651855674 := by decide +kernel
  refine ⟨rank74 6640, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_9 : TransitionSources.Free 2330 10 (bank42 4592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2330 = 74563736244195 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2331 = 87810389098707 := by decide +kernel
  refine ⟨rank42 4592, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_10 : TransitionSources.Free 2330 5 (bank32 2251) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2330 = 13885373393712 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2331 = 16158442240944 := by decide +kernel
  refine ⟨rank32 2251, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_11 : TransitionSources.Free 2330 25 (bank140 4025) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2330 = 536250432966204 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4025)) 2331 = 694491297922125 := by decide +kernel
  refine ⟨rank140 4025, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_12 : TransitionSources.Free 2330 14 (bank85 2922) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2330 = 94839384845650 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2331 = 116525408141808 := by decide +kernel
  refine ⟨rank85 2922, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_13 : TransitionSources.Free 2330 41 (bank119 45346) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2330 = 43826330730955254 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45346)) 2331 = 55971140291098878 := by decide +kernel
  refine ⟨rank119 45346, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_14 : TransitionSources.Free 2330 3 (bank23 1901) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2330 = 7567349662866 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2331 = 8733490373940 := by decide +kernel
  refine ⟨rank23 1901, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_15 : TransitionSources.Free 2330 65 (bank198 9892) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2330 = 11947561435235764 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9892)) 2331 = 16517580597415053 := by decide +kernel
  refine ⟨rank198 9892, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_16 : TransitionSources.Free 2330 76 (bank180 68470) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2330 = 349820511963063804 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 68470)) 2331 = 474548931119622762 := by decide +kernel
  refine ⟨rank180 68470, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_17 : TransitionSources.Free 2330 2 (bank14 1832) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2330 = 5657442149931 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2331 = 6483305932740 := by decide +kernel
  refine ⟨rank14 1832, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_18 : TransitionSources.Free 2330 76 (bank212 10890) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2330 = 22373408610184472 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10890)) 2331 = 31458395343003300 := by decide +kernel
  refine ⟨rank212 10890, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_19 : TransitionSources.Free 2330 76 (bank174 186283) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2330 = 2491794787779967180 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 186283)) 2331 = 3354001643953885680 := by decide +kernel
  refine ⟨rank174 186283, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

theorem sources : plan.Sources 2330 (Band.near).last Prefix6969Helper.helperBank 128637 2 1 257275 := by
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
