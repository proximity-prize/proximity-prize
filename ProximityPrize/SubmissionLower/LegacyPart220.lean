-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart219

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_R6960RescueSourceReceipt5
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
theorem moment_5949_1250 : momentEstimate 5949 1250 = 33568648660145 :=
  MiscMom.moment_of_fast 5949 1250 _ (by decide +kernel)
theorem moment_5949_1297 : momentEstimate 5949 1297 = 34550690014738 :=
  MiscMom.moment_of_fast 5949 1297 _ (by decide +kernel)
theorem moment_9203_1934 : momentEstimate 9203 1934 = 192177638347017 :=
  MiscMom.moment_of_fast 9203 1934 _ (by decide +kernel)
theorem moment_9203_2007 : momentEstimate 9203 2007 = 197823002949183 :=
  MiscMom.moment_of_fast 9203 2007 _ (by decide +kernel)
private theorem receipt_0_13_2359_0 : fastPhase (bank 0 13).shape 179818 2359 44 1 0 1 0 = 102711698418231140221728645033 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 13).shape 179818 2359 44 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_13_2359_1 : fastPhase (bank 0 13).shape 179818 2359 44 1 0 1 1 = 102533907358485368512026814430 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 13).shape 179818 2359 44 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_13_2360_0 : fastPhase (bank 0 13).shape 179818 2360 44 1 0 1 0 = 102712464546872877933358115936 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 13).shape 179818 2360 44 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_13_2360_1 : fastPhase (bank 0 13).shape 179818 2360 44 1 0 1 1 = 102534672464305473736607174623 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 13).shape 179818 2360 44 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_13 : Checked (bank 0 13) 44 0 1 := by
  refine checked_from_values (bank 0 13) 44 0 1
    (P3_7_1.checked (bank 0 13) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_5949_1250)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_13_2359_0 receipt_0_13_2359_1 receipt_0_13_2360_0 receipt_0_13_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_13_2359_0 : fastPhase (bank 1 13).shape 179818 2359 44 1 0 2 0 = 92281793760472454753464385535 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 13).shape 179818 2359 44 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_13_2359_1 : fastPhase (bank 1 13).shape 179818 2359 44 1 0 2 1 = 92121694450063845350893198868 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 13).shape 179818 2359 44 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_13_2360_0 : fastPhase (bank 1 13).shape 179818 2360 44 1 0 2 0 = 92282482287450778148378949717 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 13).shape 179818 2360 44 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_13_2360_1 : fastPhase (bank 1 13).shape 179818 2360 44 1 0 2 1 = 92122382054733067492194387750 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 13).shape 179818 2360 44 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_13 : Checked (bank 1 13) 44 0 2 := by
  refine checked_from_values (bank 1 13) 44 0 2
    (P3_7_1.checked (bank 1 13) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_5949_1250)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_13_2359_0 receipt_1_13_2359_1 receipt_1_13_2360_0 receipt_1_13_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_13_2359_0 : fastPhase (bank 2 13).shape 179818 2359 44 1 0 7 0 = 48793110741391437107381889015 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 13).shape 179818 2359 44 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_13_2359_1 : fastPhase (bank 2 13).shape 179818 2359 44 1 0 7 1 = 48707068861472915513580528354 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 13).shape 179818 2359 44 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_13_2360_0 : fastPhase (bank 2 13).shape 179818 2360 44 1 0 7 0 = 48793475539848559349194868748 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 13).shape 179818 2360 44 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_13_2360_1 : fastPhase (bank 2 13).shape 179818 2360 44 1 0 7 1 = 48707433159399912987764728161 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 13).shape 179818 2360 44 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_13 : Checked (bank 2 13) 44 0 7 := by
  refine checked_from_values (bank 2 13) 44 0 7
    (P3_7_1.checked (bank 2 13) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_5949_1250)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_13_2359_0 receipt_2_13_2359_1 receipt_2_13_2360_0 receipt_2_13_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_13_2359_0 : fastPhase (bank 3 13).shape 179818 2359 44 1 1 1 0 = 11609680629376337490344281535 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 13).shape 179818 2359 44 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_13_2359_1 : fastPhase (bank 3 13).shape 179818 2359 44 1 1 1 1 = 11589930306966073904174070540 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 13).shape 179818 2359 44 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_13_2360_0 : fastPhase (bank 3 13).shape 179818 2360 44 1 1 1 0 = 11609755475521912288768996885 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 13).shape 179818 2360 44 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_13_2360_1 : fastPhase (bank 3 13).shape 179818 2360 44 1 1 1 1 = 11590005034481109344187613380 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 13).shape 179818 2360 44 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_13 : Checked (bank 3 13) 44 1 1 := by
  refine checked_from_values (bank 3 13) 44 1 1
    (P3_7_1.checked (bank 3 13) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_5949_1297)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_13_2359_0 receipt_3_13_2359_1 receipt_3_13_2360_0 receipt_3_13_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_0_14_2359_0 : fastPhase (bank 0 14).shape 179818 2359 73 1 0 1 0 = 1357473041547824048694646719881 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 14).shape 179818 2359 73 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_14_2359_1 : fastPhase (bank 0 14).shape 179818 2359 73 1 0 1 1 = 1355953397829384873155994594879 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 14).shape 179818 2359 73 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_14_2360_0 : fastPhase (bank 0 14).shape 179818 2360 73 1 0 1 0 = 1357483140269753429863146178817 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 14).shape 179818 2360 73 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_14_2360_1 : fastPhase (bank 0 14).shape 179818 2360 73 1 0 1 1 = 1355963487837478272169714795887 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 14).shape 179818 2360 73 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_14 : Checked (bank 0 14) 73 0 1 := by
  refine checked_from_values (bank 0 14) 73 0 1
    (P3_7_1.checked (bank 0 14) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9203_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_14_2359_0 receipt_0_14_2359_1 receipt_0_14_2360_0 receipt_0_14_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_14_2359_0 : fastPhase (bank 1 14).shape 179818 2359 73 1 0 2 0 = 1219593559514219936120862741102 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 14).shape 179818 2359 73 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_14_2359_1 : fastPhase (bank 1 14).shape 179818 2359 73 1 0 2 1 = 1218225115548612349662522785272 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 14).shape 179818 2359 73 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_14_2360_0 : fastPhase (bank 1 14).shape 179818 2360 73 1 0 2 0 = 1219602635127701619172035318283 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 14).shape 179818 2360 73 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_14_2360_1 : fastPhase (bank 1 14).shape 179818 2360 73 1 0 2 1 = 1218234183304237357628745483090 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 14).shape 179818 2360 73 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_14 : Checked (bank 1 14) 73 0 2 := by
  refine checked_from_values (bank 1 14) 73 0 2
    (P3_7_1.checked (bank 1 14) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9203_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_14_2359_0 receipt_1_14_2359_1 receipt_1_14_2360_0 receipt_1_14_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_14_2359_0 : fastPhase (bank 2 14).shape 179818 2359 73 1 0 7 0 = 644793193181983161837461820141 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 14).shape 179818 2359 73 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_14_2359_1 : fastPhase (bank 2 14).shape 179818 2359 73 1 0 7 1 = 644057598574338546928043839147 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 14).shape 179818 2359 73 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_14_2360_0 : fastPhase (bank 2 14).shape 179818 2360 73 1 0 7 0 = 644798001454435333963236430720 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 14).shape 179818 2360 73 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_14_2360_1 : fastPhase (bank 2 14).shape 179818 2360 73 1 0 7 1 = 644062402580646894395942684457 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 14).shape 179818 2360 73 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_14 : Checked (bank 2 14) 73 0 7 := by
  refine checked_from_values (bank 2 14) 73 0 7
    (P3_7_1.checked (bank 2 14) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9203_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_14_2359_0 receipt_2_14_2359_1 receipt_2_14_2360_0 receipt_2_14_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_14_2359_0 : fastPhase (bank 3 14).shape 179818 2359 73 1 1 1 0 = 157094188441043571257248019850 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 14).shape 179818 2359 73 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_14_2359_1 : fastPhase (bank 3 14).shape 179818 2359 73 1 1 1 1 = 156921373852161721995599838438 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 14).shape 179818 2359 73 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_14_2360_0 : fastPhase (bank 3 14).shape 179818 2360 73 1 1 1 0 = 157095198272471502169309653792 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 14).shape 179818 2360 73 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_14_2360_1 : fastPhase (bank 3 14).shape 179818 2360 73 1 1 1 1 = 156922382648932984489038241392 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 14).shape 179818 2360 73 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_14 : Checked (bank 3 14) 73 1 1 := by
  refine checked_from_values (bank 3 14) 73 1 1
    (P3_7_1.checked (bank 3 14) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9203_2007)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_14_2359_0 receipt_3_14_2359_1 receipt_3_14_2360_0 receipt_3_14_2360_1 (by decide +kernel) (by decide +kernel)
def group5_stage (i : Fin 2) : Fin 17 :=
  ⟨13+i.val, by have := i.isLt; omega⟩
theorem group5_checked (rect : Fin 4) (i : Fin 2) :
    Checked (bank rect (group5_stage i)) (reserve (group5_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_13
    · exact receipt_1_13
    · exact receipt_2_13
    · exact receipt_3_13
  · fin_cases rect
    · exact receipt_0_14
    · exact receipt_1_14
    · exact receipt_2_14
    · exact receipt_3_14
end Lower6960.RescueSource
end ZMerged_R6960RescueSourceReceipt5
section ZMerged_R6960RescueSourceReceipt7
section Merged_R6960RescueSourceLargest
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
def largestBank : Bank := ⟨⟨9071,12604,2749,270589⟩,22490098892800000,695862530200649⟩
theorem moment_12604_2749 : momentEstimate 12604 2749 = 695862530200649 :=
  MiscMom.moment_of_fast 12604 2749 _ (by decide +kernel)
private theorem largest_checked_2359_0 : fastPhase largestBank.shape 179818 2359 103 1 1 1 0 = 1025939640700866133721518824400 :=
  (Opt6972MidPhase.rescue_fastPhase_eq largestBank.shape 179818 2359 103 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem largest_checked_2359_1 : fastPhase largestBank.shape 179818 2359 103 1 1 1 1 = 1025115398596402785299097578350 :=
  (Opt6972MidPhase.rescue_fastPhase_eq largestBank.shape 179818 2359 103 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem largest_checked_2360_0 : fastPhase largestBank.shape 179818 2360 103 1 1 1 0 = 1025946226741333877479702818000 :=
  (Opt6972MidPhase.rescue_fastPhase_eq largestBank.shape 179818 2360 103 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem largest_checked_2360_1 : fastPhase largestBank.shape 179818 2360 103 1 1 1 1 = 1025121979709444644175769332250 :=
  (Opt6972MidPhase.rescue_fastPhase_eq largestBank.shape 179818 2360 103 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem largest_checked : Checked largestBank 103 1 1 := by
  refine checked_from_values largestBank 103 1 1
    (P3_7_1.checked largestBank rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_12604_2749)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) largest_checked_2359_0 largest_checked_2359_1 largest_checked_2360_0 largest_checked_2360_1 (by decide +kernel) (by decide +kernel)
end Lower6960.RescueSource
end Merged_R6960RescueSourceLargest
section Merged_R6960RescueSourceReceipt7
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
theorem moment_12604_2649 : momentEstimate 12604 2649 = 675999454048899 :=
  MiscMom.moment_of_fast 12604 2649 _ (by decide +kernel)
private theorem receipt_0_16_2359_0 : fastPhase (bank 0 16).shape 179818 2359 103 1 0 1 0 = 8701547274758692303402592359177 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 16).shape 179818 2359 103 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_16_2359_1 : fastPhase (bank 0 16).shape 179818 2359 103 1 0 1 1 = 8694433187373965699721769075767 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 16).shape 179818 2359 103 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_16_2360_0 : fastPhase (bank 0 16).shape 179818 2360 103 1 0 1 0 = 8701611928848909434972893579286 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 16).shape 179818 2360 103 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_16_2360_1 : fastPhase (bank 0 16).shape 179818 2360 103 1 0 1 1 = 8694497800732690093366306377813 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 16).shape 179818 2360 103 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_16 : Checked (bank 0 16) 103 0 1 := by
  refine checked_from_values (bank 0 16) 103 0 1
    (P3_7_1.checked (bank 0 16) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_12604_2649)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_16_2359_0 receipt_0_16_2359_1 receipt_0_16_2360_0 receipt_0_16_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_16_2359_0 : fastPhase (bank 1 16).shape 179818 2359 103 1 0 2 0 = 7817453501148140640086761109995 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 16).shape 179818 2359 103 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_16_2359_1 : fastPhase (bank 1 16).shape 179818 2359 103 1 0 2 1 = 7811047249149639688255160260215 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 16).shape 179818 2359 103 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_16_2360_0 : fastPhase (bank 1 16).shape 179818 2360 103 1 0 2 0 = 7817511603332647476802315952888 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 16).shape 179818 2360 103 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_16_2360_1 : fastPhase (bank 1 16).shape 179818 2360 103 1 0 2 1 = 7811105314603021824740670274638 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 16).shape 179818 2360 103 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_16 : Checked (bank 1 16) 103 0 2 := by
  refine checked_from_values (bank 1 16) 103 0 2
    (P3_7_1.checked (bank 1 16) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_12604_2649)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_16_2359_0 receipt_1_16_2359_1 receipt_1_16_2360_0 receipt_1_16_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_16_2359_0 : fastPhase (bank 2 16).shape 179818 2359 103 1 0 7 0 = 4132385379665852660403532814740 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 16).shape 179818 2359 103 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_16_2359_1 : fastPhase (bank 2 16).shape 179818 2359 103 1 0 7 1 = 4128941474788584460003081390725 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 16).shape 179818 2359 103 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_16_2360_0 : fastPhase (bank 2 16).shape 179818 2360 103 1 0 7 0 = 4132416158342784970854289676663 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 16).shape 179818 2360 103 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_16_2360_1 : fastPhase (bank 2 16).shape 179818 2360 103 1 0 7 1 = 4128972233518950339786008169513 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 16).shape 179818 2360 103 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_16 : Checked (bank 2 16) 103 0 7 := by
  refine checked_from_values (bank 2 16) 103 0 7
    (P3_7_1.checked (bank 2 16) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_12604_2649)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_16_2359_0 receipt_2_16_2359_1 receipt_2_16_2360_0 receipt_2_16_2360_1 (by decide +kernel) (by decide +kernel)
def group7_stage (i : Fin 1) : Fin 17 :=
  ⟨16+i.val, by have := i.isLt; omega⟩
theorem group7_checked (rect : Fin 4) (i : Fin 1) :
    Checked (bank rect (group7_stage i)) (reserve (group7_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_16
    · exact receipt_1_16
    · exact receipt_2_16
    · exact largest_checked
end Lower6960.RescueSource
end Merged_R6960RescueSourceReceipt7
end ZMerged_R6960RescueSourceReceipt7
section ZMerged_R6960RescueSourceReceipt6
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
theorem moment_9204_1934 : momentEstimate 9204 1934 = 192244798810122 :=
  MiscMom.moment_of_fast 9204 1934 _ (by decide +kernel)
theorem moment_9204_2007 : momentEstimate 9204 2007 = 197892215121891 :=
  MiscMom.moment_of_fast 9204 2007 _ (by decide +kernel)
private theorem receipt_0_15_2359_0 : fastPhase (bank 0 15).shape 179818 2359 76 1 0 1 0 = 1600202301465929054940144543078 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 15).shape 179818 2359 76 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_15_2359_1 : fastPhase (bank 0 15).shape 179818 2359 76 1 0 1 1 = 1598411246754742253948930063994 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 15).shape 179818 2359 76 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_15_2360_0 : fastPhase (bank 0 15).shape 179818 2360 76 1 0 1 0 = 1600214186311514313602889398166 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 15).shape 179818 2360 76 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_15_2360_1 : fastPhase (bank 0 15).shape 179818 2360 76 1 0 1 1 = 1598423121351374426226504619125 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 15).shape 179818 2360 76 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_15 : Checked (bank 0 15) 76 0 1 := by
  refine checked_from_values (bank 0 15) 76 0 1
    (P3_7_1.checked (bank 0 15) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9204_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_15_2359_0 receipt_0_15_2359_1 receipt_0_15_2360_0 receipt_0_15_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_15_2359_0 : fastPhase (bank 1 15).shape 179818 2359 76 1 0 2 0 = 1437929573122512251644354724192 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 15).shape 179818 2359 76 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_15_2359_1 : fastPhase (bank 1 15).shape 179818 2359 76 1 0 2 1 = 1436316722975544637018026752586 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 15).shape 179818 2359 76 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_15_2360_0 : fastPhase (bank 1 15).shape 179818 2360 76 1 0 2 0 = 1437940255605722453466119367866 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 15).shape 179818 2360 76 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_15_2360_1 : fastPhase (bank 1 15).shape 179818 2360 76 1 0 2 1 = 1436327396217576801059725859603 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 15).shape 179818 2360 76 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_15 : Checked (bank 1 15) 76 0 2 := by
  refine checked_from_values (bank 1 15) 76 0 2
    (P3_7_1.checked (bank 1 15) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9204_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_15_2359_0 receipt_1_15_2359_1 receipt_1_15_2360_0 receipt_1_15_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_15_2359_0 : fastPhase (bank 2 15).shape 179818 2359 76 1 0 7 0 = 760865093746339284137006334098 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 15).shape 179818 2359 76 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_15_2359_1 : fastPhase (bank 2 15).shape 179818 2359 76 1 0 7 1 = 759998524344875897883527447624 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 15).shape 179818 2359 76 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_15_2360_0 : fastPhase (bank 2 15).shape 179818 2360 76 1 0 7 0 = 760870757178191961431107370736 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 15).shape 179818 2360 76 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_15_2360_1 : fastPhase (bank 2 15).shape 179818 2360 76 1 0 7 1 = 760004182765664702307412383392 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 15).shape 179818 2360 76 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_15 : Checked (bank 2 15) 76 0 7 := by
  refine checked_from_values (bank 2 15) 76 0 7
    (P3_7_1.checked (bank 2 15) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9204_1934)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_15_2359_0 receipt_2_15_2359_1 receipt_2_15_2360_0 receipt_2_15_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_15_2359_0 : fastPhase (bank 3 15).shape 179818 2359 76 1 1 1 0 = 165587488037145338025300521754 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 15).shape 179818 2359 76 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_15_2359_1 : fastPhase (bank 3 15).shape 179818 2359 76 1 1 1 1 = 165405362302509560979497940498 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 15).shape 179818 2359 76 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_15_2360_0 : fastPhase (bank 3 15).shape 179818 2360 76 1 1 1 0 = 165588550578039070872270127254 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 15).shape 179818 2360 76 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_15_2360_1 : fastPhase (bank 3 15).shape 179818 2360 76 1 1 1 1 = 165406423755193095271184608374 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 15).shape 179818 2360 76 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_15 : Checked (bank 3 15) 76 1 1 := by
  refine checked_from_values (bank 3 15) 76 1 1
    (P3_7_1.checked (bank 3 15) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9204_2007)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_15_2359_0 receipt_3_15_2359_1 receipt_3_15_2360_0 receipt_3_15_2360_1 (by decide +kernel) (by decide +kernel)
def group6_stage (i : Fin 1) : Fin 17 :=
  ⟨15+i.val, by have := i.isLt; omega⟩
theorem group6_checked (rect : Fin 4) (i : Fin 1) :
    Checked (bank rect (group6_stage i)) (reserve (group6_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_15
    · exact receipt_1_15
    · exact receipt_2_15
    · exact receipt_3_15
end Lower6960.RescueSource
end ZMerged_R6960RescueSourceReceipt6
section ZMerged_R6960RescueSourceReceipt4
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
theorem moment_3870_809 : momentEstimate 3870 809 = 5992280745484 :=
  MiscMom.moment_of_fast 3870 809 _ (by decide +kernel)
theorem moment_4235_890 : momentEstimate 4235 890 = 8627387690344 :=
  MiscMom.moment_of_fast 4235 890 _ (by decide +kernel)
theorem moment_4235_924 : momentEstimate 4235 924 = 8883701072242 :=
  MiscMom.moment_of_fast 4235 924 _ (by decide +kernel)
theorem moment_4255_890 : momentEstimate 4255 890 = 8759063388784 :=
  MiscMom.moment_of_fast 4255 890 _ (by decide +kernel)
theorem moment_4866_1061 : momentEstimate 4866 1061 = 15471861206598 :=
  MiscMom.moment_of_fast 4866 1061 _ (by decide +kernel)
private theorem receipt_0_11_2359_0 : fastPhase (bank 0 11).shape 179818 2359 32 1 0 1 0 = 33660689143245135698699460358 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 11).shape 179818 2359 32 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_11_2359_1 : fastPhase (bank 0 11).shape 179818 2359 32 1 0 1 1 = 33591825055288519607034668076 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 11).shape 179818 2359 32 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_11_2360_0 : fastPhase (bank 0 11).shape 179818 2360 32 1 0 1 0 = 33660941128604399982767708549 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 11).shape 179818 2360 32 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_11_2360_1 : fastPhase (bank 0 11).shape 179818 2360 32 1 0 1 1 = 33592076647400794618432613622 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 11).shape 179818 2360 32 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_11 : Checked (bank 0 11) 32 0 1 := by
  refine checked_from_values (bank 0 11) 32 0 1
    (P3_7_1.checked (bank 0 11) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4866_1061)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_11_2359_0 receipt_0_11_2359_1 receipt_0_11_2360_0 receipt_0_11_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_11_2359_0 : fastPhase (bank 1 11).shape 179818 2359 32 1 0 2 0 = 29973256769847810071590924878 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 11).shape 179818 2359 32 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_11_2359_1 : fastPhase (bank 1 11).shape 179818 2359 32 1 0 2 1 = 29911793300376349122971019273 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 11).shape 179818 2359 32 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_11_2360_0 : fastPhase (bank 1 11).shape 179818 2360 32 1 0 2 0 = 29973481219127074316210382978 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 11).shape 179818 2360 32 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_11_2360_1 : fastPhase (bank 1 11).shape 179818 2360 32 1 0 2 1 = 29912017398147719606032082589 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 11).shape 179818 2360 32 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_11 : Checked (bank 1 11) 32 0 2 := by
  refine checked_from_values (bank 1 11) 32 0 2
    (P3_7_1.checked (bank 1 11) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4866_1061)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_11_2359_0 receipt_1_11_2359_1 receipt_1_11_2360_0 receipt_1_11_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_11_2359_0 : fastPhase (bank 2 11).shape 179818 2359 32 1 0 7 0 = 14849183624768987533235392190 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 11).shape 179818 2359 32 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_11_2359_1 : fastPhase (bank 2 11).shape 179818 2359 32 1 0 7 1 = 14818198759828604233033488672 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 11).shape 179818 2359 32 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_11_2360_0 : fastPhase (bank 2 11).shape 179818 2360 32 1 0 7 0 = 14849295073656338181377607277 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 11).shape 179818 2360 32 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_11_2360_1 : fastPhase (bank 2 11).shape 179818 2360 32 1 0 7 1 = 14818310029569716465714973050 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 11).shape 179818 2360 32 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_11 : Checked (bank 2 11) 32 0 7 := by
  refine checked_from_values (bank 2 11) 32 0 7
    (P3_7_1.checked (bank 2 11) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4866_1061)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_11_2359_0 receipt_2_11_2359_1 receipt_2_11_2360_0 receipt_2_11_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_11_2359_0 : fastPhase (bank 3 11).shape 179818 2359 32 1 1 1 0 = 1242835493235765842258685801 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 11).shape 179818 2359 32 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_11_2359_1 : fastPhase (bank 3 11).shape 179818 2359 32 1 1 1 1 = 1239471713883594216371155029 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 11).shape 179818 2359 32 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_11_2360_0 : fastPhase (bank 3 11).shape 179818 2360 32 1 1 1 0 = 1242843594654362360920877844 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 11).shape 179818 2360 32 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_11_2360_1 : fastPhase (bank 3 11).shape 179818 2360 32 1 1 1 1 = 1239479794830088271991583044 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 11).shape 179818 2360 32 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_11 : Checked (bank 3 11) 32 1 1 := by
  refine checked_from_values (bank 3 11) 32 1 1
    (P3_7_1.checked (bank 3 11) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_3870_809)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_11_2359_0 receipt_3_11_2359_1 receipt_3_11_2360_0 receipt_3_11_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_0_12_2359_0 : fastPhase (bank 0 12).shape 179818 2359 31 1 0 1 0 = 18327076493355066686497722098 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 12).shape 179818 2359 31 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_12_2359_1 : fastPhase (bank 0 12).shape 179818 2359 31 1 0 1 1 = 18282563063587017403936991164 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 12).shape 179818 2359 31 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_12_2360_0 : fastPhase (bank 0 12).shape 179818 2360 31 1 0 1 0 = 18327214102873882765583798724 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 12).shape 179818 2360 31 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_12_2360_1 : fastPhase (bank 0 12).shape 179818 2360 31 1 0 1 1 = 18282700415733949553918024625 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 12).shape 179818 2360 31 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_12 : Checked (bank 0 12) 31 0 1 := by
  refine checked_from_values (bank 0 12) 31 0 1
    (P3_7_1.checked (bank 0 12) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4255_890)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_12_2359_0 receipt_0_12_2359_1 receipt_0_12_2360_0 receipt_0_12_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_12_2359_0 : fastPhase (bank 1 12).shape 179818 2359 31 1 0 2 0 = 16494037572303343786654768185 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 12).shape 179818 2359 31 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_12_2359_1 : fastPhase (bank 1 12).shape 179818 2359 31 1 0 2 1 = 16453898761115778681793170603 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 12).shape 179818 2359 31 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_12_2360_0 : fastPhase (bank 1 12).shape 179818 2360 31 1 0 2 0 = 16494161448857557939694459632 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 12).shape 179818 2360 31 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_12_2360_1 : fastPhase (bank 1 12).shape 179818 2360 31 1 0 2 1 = 16454022405316240686251072274 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 12).shape 179818 2360 31 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_12 : Checked (bank 1 12) 31 0 2 := by
  refine checked_from_values (bank 1 12) 31 0 2
    (P3_7_1.checked (bank 1 12) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4255_890)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_12_2359_0 receipt_1_12_2359_1 receipt_1_12_2360_0 receipt_1_12_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_12_2359_0 : fastPhase (bank 2 12).shape 179818 2359 31 1 0 7 0 = 8872564966353450360433379584 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 12).shape 179818 2359 31 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_12_2359_1 : fastPhase (bank 2 12).shape 179818 2359 31 1 0 7 1 = 8850673339054901114152263434 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 12).shape 179818 2359 31 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_12_2360_0 : fastPhase (bank 2 12).shape 179818 2360 31 1 0 7 0 = 8872631279443071375999866499 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 12).shape 179818 2360 31 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_12_2360_1 : fastPhase (bank 2 12).shape 179818 2360 31 1 0 7 1 = 8850739525008277395433061120 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 12).shape 179818 2360 31 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_12 : Checked (bank 2 12) 31 0 7 := by
  refine checked_from_values (bank 2 12) 31 0 7
    (P3_7_1.checked (bank 2 12) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4235_890)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_12_2359_0 receipt_2_12_2359_1 receipt_2_12_2360_0 receipt_2_12_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_12_2359_0 : fastPhase (bank 3 12).shape 179818 2359 31 1 1 1 0 = 1684334238450222833949307755 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 12).shape 179818 2359 31 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_12_2359_1 : fastPhase (bank 3 12).shape 179818 2359 31 1 1 1 1 = 1680315587253232572086908695 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 12).shape 179818 2359 31 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_12_2360_0 : fastPhase (bank 3 12).shape 179818 2360 31 1 1 1 0 = 1684345096457878381577422155 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 12).shape 179818 2360 31 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_12_2360_1 : fastPhase (bank 3 12).shape 179818 2360 31 1 1 1 1 = 1680326421126712082405821755 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 12).shape 179818 2360 31 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_12 : Checked (bank 3 12) 31 1 1 := by
  refine checked_from_values (bank 3 12) 31 1 1
    (P3_7_1.checked (bank 3 12) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4235_924)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_12_2359_0 receipt_3_12_2359_1 receipt_3_12_2360_0 receipt_3_12_2360_1 (by decide +kernel) (by decide +kernel)
def group4_stage (i : Fin 2) : Fin 17 :=
  ⟨11+i.val, by have := i.isLt; omega⟩
theorem group4_checked (rect : Fin 4) (i : Fin 2) :
    Checked (bank rect (group4_stage i)) (reserve (group4_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_11
    · exact receipt_1_11
    · exact receipt_2_11
    · exact receipt_3_11
  · fin_cases rect
    · exact receipt_0_12
    · exact receipt_1_12
    · exact receipt_2_12
    · exact receipt_3_12
end Lower6960.RescueSource
end ZMerged_R6960RescueSourceReceipt4
section ZMerged_R6960RescueSourceReceipt3
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
theorem moment_2091_456 : momentEstimate 2091 456 = 528831085877 :=
  MiscMom.moment_of_fast 2091 456 _ (by decide +kernel)
theorem moment_2100_439 : momentEstimate 2100 439 = 520524444033 :=
  MiscMom.moment_of_fast 2100 439 _ (by decide +kernel)
theorem moment_2678_563 : momentEstimate 2678 563 = 1381475727537 :=
  MiscMom.moment_of_fast 2678 563 _ (by decide +kernel)
theorem moment_2678_584 : momentEstimate 2678 584 = 1421525065183 :=
  MiscMom.moment_of_fast 2678 584 _ (by decide +kernel)
theorem moment_2726_570 : momentEstimate 2726 570 = 1476869586813 :=
  MiscMom.moment_of_fast 2726 570 _ (by decide +kernel)
theorem moment_3438_750 : momentEstimate 3438 750 = 3859704881140 :=
  MiscMom.moment_of_fast 3438 750 _ (by decide +kernel)
private theorem receipt_0_8_2359_0 : fastPhase (bank 0 8).shape 179818 2359 16 1 0 1 0 = 1232157488973810264378926772 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 8).shape 179818 2359 16 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_8_2359_1 : fastPhase (bank 0 8).shape 179818 2359 16 1 0 1 1 = 1227432693126806080448810056 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 8).shape 179818 2359 16 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_8_2360_0 : fastPhase (bank 0 8).shape 179818 2360 16 1 0 1 0 = 1232166742092095404938999713 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 8).shape 179818 2360 16 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_8_2360_1 : fastPhase (bank 0 8).shape 179818 2360 16 1 0 1 1 = 1227441918843231792654734460 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 8).shape 179818 2360 16 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_8 : Checked (bank 0 8) 16 0 1 := by
  refine checked_from_values (bank 0 8) 16 0 1
    (P3_7_1.checked (bank 0 8) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2678_563)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_8_2359_0 receipt_0_8_2359_1 receipt_0_8_2360_0 receipt_0_8_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_8_2359_0 : fastPhase (bank 1 8).shape 179818 2359 16 1 0 2 0 = 1107094408873269185185810749 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 8).shape 179818 2359 16 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_8_2359_1 : fastPhase (bank 1 8).shape 179818 2359 16 1 0 2 1 = 1102841140258512452297258320 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 8).shape 179818 2359 16 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_8_2360_0 : fastPhase (bank 1 8).shape 179818 2360 16 1 0 2 0 = 1107102724767319488862970598 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 8).shape 179818 2360 16 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_8_2360_1 : fastPhase (bank 1 8).shape 179818 2360 16 1 0 2 1 = 1102849431457158291868243023 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 8).shape 179818 2360 16 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_8 : Checked (bank 1 8) 16 0 2 := by
  refine checked_from_values (bank 1 8) 16 0 2
    (P3_7_1.checked (bank 1 8) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2678_563)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_8_2359_0 receipt_1_8_2359_1 receipt_1_8_2360_0 receipt_1_8_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_8_2359_0 : fastPhase (bank 2 8).shape 179818 2359 16 1 0 7 0 = 585034184204402944456480281 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 8).shape 179818 2359 16 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_8_2359_1 : fastPhase (bank 2 8).shape 179818 2359 16 1 0 7 1 = 582755732474326911158434477 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 8).shape 179818 2359 16 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_8_2360_0 : fastPhase (bank 2 8).shape 179818 2360 16 1 0 7 0 = 585038586162608078110730745 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 8).shape 179818 2360 16 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_8_2360_1 : fastPhase (bank 2 8).shape 179818 2360 16 1 0 7 1 = 582760121095273397318020224 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 8).shape 179818 2360 16 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_8 : Checked (bank 2 8) 16 0 7 := by
  refine checked_from_values (bank 2 8) 16 0 7
    (P3_7_1.checked (bank 2 8) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2678_563)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_8_2359_0 receipt_2_8_2359_1 receipt_2_8_2360_0 receipt_2_8_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_8_2359_0 : fastPhase (bank 3 8).shape 179818 2359 16 1 1 1 0 = 109201000752084963409598586 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 8).shape 179818 2359 16 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_8_2359_1 : fastPhase (bank 3 8).shape 179818 2359 16 1 1 1 1 = 108789344370429278708276124 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 8).shape 179818 2359 16 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_8_2360_0 : fastPhase (bank 3 8).shape 179818 2360 16 1 1 1 0 = 109201709925801261665163657 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 8).shape 179818 2360 16 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_8_2360_1 : fastPhase (bank 3 8).shape 179818 2360 16 1 1 1 1 = 108790051051514190578092002 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 8).shape 179818 2360 16 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_8 : Checked (bank 3 8) 16 1 1 := by
  refine checked_from_values (bank 3 8) 16 1 1
    (P3_7_1.checked (bank 3 8) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2678_584)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_8_2359_0 receipt_3_8_2359_1 receipt_3_8_2360_0 receipt_3_8_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_0_9_2359_0 : fastPhase (bank 0 9).shape 179818 2359 10 1 0 1 0 = 259707070416901245955592262 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 9).shape 179818 2359 10 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_9_2359_1 : fastPhase (bank 0 9).shape 179818 2359 10 1 0 1 1 = 258431315290432078243089352 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 9).shape 179818 2359 10 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_9_2360_0 : fastPhase (bank 0 9).shape 179818 2360 10 1 0 1 0 = 259709043213596586942148409 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 9).shape 179818 2360 10 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_9_2360_1 : fastPhase (bank 0 9).shape 179818 2360 10 1 0 1 1 = 258433280599274765119960845 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 9).shape 179818 2360 10 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_9 : Checked (bank 0 9) 10 0 1 := by
  refine checked_from_values (bank 0 9) 10 0 1
    (P3_7_1.checked (bank 0 9) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2100_439)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_9_2359_0 receipt_0_9_2359_1 receipt_0_9_2360_0 receipt_0_9_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_9_2359_0 : fastPhase (bank 1 9).shape 179818 2359 10 1 0 2 0 = 233701338827268645797806012 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 9).shape 179818 2359 10 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_9_2359_1 : fastPhase (bank 1 9).shape 179818 2359 10 1 0 2 1 = 232551084270889353868783426 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 9).shape 179818 2359 10 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_9_2360_0 : fastPhase (bank 1 9).shape 179818 2360 10 1 0 2 0 = 233703114514376763274911400 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 9).shape 179818 2360 10 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_9_2360_1 : fastPhase (bank 1 9).shape 179818 2360 10 1 0 2 1 = 232552853198765527313763753 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 9).shape 179818 2360 10 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_9 : Checked (bank 1 9) 10 0 2 := by
  refine checked_from_values (bank 1 9) 10 0 2
    (P3_7_1.checked (bank 1 9) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2100_439)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_9_2359_0 receipt_1_9_2359_1 receipt_1_9_2360_0 receipt_1_9_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_9_2359_0 : fastPhase (bank 2 9).shape 179818 2359 10 1 0 7 0 = 124868418508611234465471870 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 9).shape 179818 2359 10 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_9_2359_1 : fastPhase (bank 2 9).shape 179818 2359 10 1 0 7 1 = 124245161166008219890152552 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 9).shape 179818 2359 10 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_9_2360_0 : fastPhase (bank 2 9).shape 179818 2360 10 1 0 7 0 = 124869368947775142788841843 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 9).shape 179818 2360 10 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_9_2360_1 : fastPhase (bank 2 9).shape 179818 2360 10 1 0 7 1 = 124246107911987614931667384 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 9).shape 179818 2360 10 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_9 : Checked (bank 2 9) 10 0 7 := by
  refine checked_from_values (bank 2 9) 10 0 7
    (P3_7_1.checked (bank 2 9) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2100_439)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_9_2359_0 receipt_2_9_2359_1 receipt_2_9_2360_0 receipt_2_9_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_9_2359_0 : fastPhase (bank 3 9).shape 179818 2359 10 1 1 1 0 = 24341093532101439978941016 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 9).shape 179818 2359 10 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_9_2359_1 : fastPhase (bank 3 9).shape 179818 2359 10 1 1 1 1 = 24223681863124717243261220 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 9).shape 179818 2359 10 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_9_2360_0 : fastPhase (bank 3 9).shape 179818 2360 10 1 1 1 0 = 24341252479784454685899778 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 9).shape 179818 2360 10 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_9_2360_1 : fastPhase (bank 3 9).shape 179818 2360 10 1 1 1 1 = 24223840095445456679672828 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 9).shape 179818 2360 10 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_9 : Checked (bank 3 9) 10 1 1 := by
  refine checked_from_values (bank 3 9) 10 1 1
    (P3_7_1.checked (bank 3 9) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2091_456)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_9_2359_0 receipt_3_9_2359_1 receipt_3_9_2360_0 receipt_3_9_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_0_10_2359_0 : fastPhase (bank 0 10).shape 179818 2359 20 1 0 1 0 = 4535339112348238262148534998 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 10).shape 179818 2359 20 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_10_2359_1 : fastPhase (bank 0 10).shape 179818 2359 20 1 0 1 1 = 4522223681780035675790297272 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 10).shape 179818 2359 20 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_10_2360_0 : fastPhase (bank 0 10).shape 179818 2360 20 1 0 1 0 = 4535373193524865425478033015 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 10).shape 179818 2360 20 1 0 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_0_10_2360_1 : fastPhase (bank 0 10).shape 179818 2360 20 1 0 1 1 = 4522257687725180157673050774 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 0 10).shape 179818 2360 20 1 0 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_0_10 : Checked (bank 0 10) 20 0 1 := by
  refine checked_from_values (bank 0 10) 20 0 1
    (P3_7_1.checked (bank 0 10) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_3438_750)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_10_2359_0 receipt_0_10_2359_1 receipt_0_10_2360_0 receipt_0_10_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_1_10_2359_0 : fastPhase (bank 1 10).shape 179818 2359 20 1 0 2 0 = 4038070190557592770966927082 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 10).shape 179818 2359 20 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_10_2359_1 : fastPhase (bank 1 10).shape 179818 2359 20 1 0 2 1 = 4026366526835941485530114599 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 10).shape 179818 2359 20 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_10_2360_0 : fastPhase (bank 1 10).shape 179818 2360 20 1 0 2 0 = 4038100543821211770198061276 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 10).shape 179818 2360 20 1 0 2 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_1_10_2360_1 : fastPhase (bank 1 10).shape 179818 2360 20 1 0 2 1 = 4026396812870283720025116615 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 1 10).shape 179818 2360 20 1 0 2 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_1_10 : Checked (bank 1 10) 20 0 2 := by
  refine checked_from_values (bank 1 10) 20 0 2
    (P3_7_1.checked (bank 1 10) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_3438_750)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_10_2359_0 receipt_1_10_2359_1 receipt_1_10_2360_0 receipt_1_10_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_2_10_2359_0 : fastPhase (bank 2 10).shape 179818 2359 20 1 0 7 0 = 1998422600822307330543028516 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 10).shape 179818 2359 20 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_10_2359_1 : fastPhase (bank 2 10).shape 179818 2359 20 1 0 7 1 = 1992532525671522094385640673 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 10).shape 179818 2359 20 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_10_2360_0 : fastPhase (bank 2 10).shape 179818 2360 20 1 0 7 0 = 1998437655415941745240702311 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 10).shape 179818 2360 20 1 0 7 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_2_10_2360_1 : fastPhase (bank 2 10).shape 179818 2360 20 1 0 7 1 = 1992547546073957086026456183 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 2 10).shape 179818 2360 20 1 0 7 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_2_10 : Checked (bank 2 10) 20 0 7 := by
  refine checked_from_values (bank 2 10) 20 0 7
    (P3_7_1.checked (bank 2 10) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_3438_750)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_10_2359_0 receipt_2_10_2359_1 receipt_2_10_2360_0 receipt_2_10_2360_1 (by decide +kernel) (by decide +kernel)
private theorem receipt_3_10_2359_0 : fastPhase (bank 3 10).shape 179818 2359 20 1 1 1 0 = 156684457788209028280440838 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 10).shape 179818 2359 20 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_10_2359_1 : fastPhase (bank 3 10).shape 179818 2359 20 1 1 1 1 = 156083214378852850698725754 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 10).shape 179818 2359 20 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_10_2360_0 : fastPhase (bank 3 10).shape 179818 2360 20 1 1 1 0 = 156685483463666023469058456 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 10).shape 179818 2360 20 1 1 1 0 (by decide) (by decide)).trans (by decide +kernel)
private theorem receipt_3_10_2360_1 : fastPhase (bank 3 10).shape 179818 2360 20 1 1 1 1 = 156084236377805537717073246 :=
  (Opt6972MidPhase.rescue_fastPhase_eq (bank 3 10).shape 179818 2360 20 1 1 1 1 (by decide) (by decide)).trans (by decide +kernel)
theorem receipt_3_10 : Checked (bank 3 10) 20 1 1 := by
  refine checked_from_values (bank 3 10) 20 1 1
    (P3_7_1.checked (bank 3 10) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2726_570)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_10_2359_0 receipt_3_10_2359_1 receipt_3_10_2360_0 receipt_3_10_2360_1 (by decide +kernel) (by decide +kernel)
def group3_stage (i : Fin 3) : Fin 17 :=
  ⟨8+i.val, by have := i.isLt; omega⟩
theorem group3_checked (rect : Fin 4) (i : Fin 3) :
    Checked (bank rect (group3_stage i)) (reserve (group3_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_8
    · exact receipt_1_8
    · exact receipt_2_8
    · exact receipt_3_8
  · fin_cases rect
    · exact receipt_0_9
    · exact receipt_1_9
    · exact receipt_2_9
    · exact receipt_3_9
  · fin_cases rect
    · exact receipt_0_10
    · exact receipt_1_10
    · exact receipt_2_10
    · exact receipt_3_10
end Lower6960.RescueSource
end ZMerged_R6960RescueSourceReceipt3
section ZMerged_R6960RescueGeometryBills
section Merged_R6960RescueSource6960
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree)
theorem checked (rect : Fin 4) (i : Fin 17) :
    Checked (bank rect i) (reserve i) (excess rect) (seed rect) := by
  fin_cases i
  · exact group0_checked rect 0
  · exact group1_checked rect 0
  · exact group1_checked rect 1
  · exact group1_checked rect 2
  · exact group1_checked rect 3
  · exact group2_checked rect 0
  · exact group2_checked rect 1
  · exact group2_checked rect 2
  · exact group3_checked rect 0
  · exact group3_checked rect 1
  · exact group3_checked rect 2
  · exact group4_checked rect 0
  · exact group4_checked rect 1
  · exact group5_checked rect 0
  · exact group5_checked rect 1
  · exact group6_checked rect 0
  · exact group7_checked rect 0
end Lower6960.RescueSource
end Merged_R6960RescueSource6960
end ZMerged_R6960RescueGeometryBills
end
