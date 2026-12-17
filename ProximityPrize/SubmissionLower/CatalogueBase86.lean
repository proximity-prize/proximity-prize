import ProximityPrize.SubmissionLower.Mid80_OrdSources
import ProximityPrize.SubmissionLower.Mid80_Leaves

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

structure Catalogue (m : Book) (mWidY g : ℕ) : Prop where
  p31_1 : Done env 2401 2703 target m mWidY g ⟨31, 32, 2, 1, 0, some 61⟩
  p31_2 : Done env 2401 2703 target m mWidY g ⟨31, 32, 3, 2, 0, some 61⟩
  p31_3 : Done env 2401 2703 target m mWidY g ⟨31, 32, 4, 3, 0, some 58⟩
  p31_4 : Done env 2401 2703 target m mWidY g ⟨31, 32, 5, 4, 0, some 56⟩
  p31_5 : Done env 2401 2703 target m mWidY g ⟨31, 32, 6, 5, 0, some 52⟩
  p31_6 : Done env 2401 2703 target m mWidY g ⟨31, 32, 7, 6, 0, some 35⟩
  p33_1 : Done env 2401 2703 target m mWidY g ⟨33, 35, 5, 1, 0, some 61⟩
  p33_2 : Done env 2401 2703 target m mWidY g ⟨33, 35, 6, 2, 0, some 61⟩
  p33_3 : Done env 2401 2703 target m mWidY g ⟨33, 35, 7, 3, 0, some 58⟩
  p33_4 : Done env 2401 2703 target m mWidY g ⟨33, 35, 8, 4, 0, some 56⟩
  p33_5 : Done env 2401 2703 target m mWidY g ⟨33, 35, 9, 5, 0, some 52⟩
  p33_6 : Done env 2401 2703 target m mWidY g ⟨33, 35, 10, 6, 0, some 35⟩
  p36_1 : Done env 2401 2703 target m mWidY g ⟨36, 38, 8, 1, 0, some 61⟩
  p36_2 : Done env 2401 2703 target m mWidY g ⟨36, 38, 9, 2, 0, some 61⟩
  p36_3 : Done env 2401 2703 target m mWidY g ⟨36, 38, 10, 3, 0, some 58⟩
  p36_4 : Done env 2401 2703 target m mWidY g ⟨36, 38, 11, 4, 0, some 56⟩
  p36_5 : Done env 2401 2703 target m mWidY g ⟨36, 38, 12, 5, 0, some 52⟩
  p36_6 : Done env 2401 2703 target m mWidY g ⟨36, 38, 13, 6, 0, some 35⟩
  p39_1 : Done env 2401 2703 target m mWidY g ⟨39, 40, 10, 1, 0, some 61⟩
  p39_2 : Done env 2401 2703 target m mWidY g ⟨39, 40, 11, 2, 0, some 61⟩
  p39_3 : Done env 2401 2703 target m mWidY g ⟨39, 40, 12, 3, 0, some 58⟩
  p39_4 : Done env 2401 2703 target m mWidY g ⟨39, 40, 13, 4, 0, some 56⟩
  p39_5 : Done env 2401 2703 target m mWidY g ⟨39, 40, 14, 5, 0, some 52⟩
  p39_6 : Done env 2401 2703 target m mWidY g ⟨39, 40, 15, 6, 0, some 35⟩
  p41_1 : Done env 2401 2703 target m mWidY g ⟨41, 42, 12, 1, 0, some 61⟩
  p41_2 : Done env 2401 2703 target m mWidY g ⟨41, 42, 13, 2, 0, some 61⟩
  p41_3 : Done env 2401 2703 target m mWidY g ⟨41, 42, 14, 3, 0, some 58⟩
  p41_4 : Done env 2401 2703 target m mWidY g ⟨41, 42, 15, 4, 0, some 56⟩
  p41_5 : Done env 2401 2703 target m mWidY g ⟨41, 42, 16, 5, 0, some 52⟩
  p41_6 : Done env 2401 2703 target m mWidY g ⟨41, 42, 17, 6, 0, some 35⟩
  p43_1 : Done env 2401 2703 target m mWidY g ⟨43, 44, 14, 1, 0, some 61⟩
  p43_2 : Done env 2401 2703 target m mWidY g ⟨43, 44, 15, 2, 0, some 61⟩
  p43_3 : Done env 2401 2703 target m mWidY g ⟨43, 44, 16, 3, 0, some 58⟩
  p43_4 : Done env 2401 2703 target m mWidY g ⟨43, 44, 17, 4, 0, some 56⟩
  p43_5 : Done env 2401 2703 target m mWidY g ⟨43, 44, 18, 5, 0, some 52⟩
  p43_6 : Done env 2401 2703 target m mWidY g ⟨43, 44, 19, 6, 0, some 35⟩
  p45_1 : Done env 2401 2703 target m mWidY g ⟨45, 46, 16, 1, 0, some 61⟩
  p45_2 : Done env 2401 2703 target m mWidY g ⟨45, 46, 17, 2, 0, some 61⟩
  p45_3 : Done env 2401 2703 target m mWidY g ⟨45, 46, 18, 3, 0, some 58⟩
  p45_4 : Done env 2401 2703 target m mWidY g ⟨45, 46, 19, 4, 0, some 56⟩
  p45_5 : Done env 2401 2703 target m mWidY g ⟨45, 46, 20, 5, 0, some 52⟩
  p45_6 : Done env 2401 2703 target m mWidY g ⟨45, 46, 21, 6, 0, some 35⟩
  p47_1 : Done env 2401 2703 target m mWidY g ⟨47, 47, 17, 1, 0, some 61⟩
  p47_2 : Done env 2401 2703 target m mWidY g ⟨47, 47, 18, 2, 0, some 61⟩
  p47_3 : Done env 2401 2703 target m mWidY g ⟨47, 47, 19, 3, 0, some 58⟩
  p47_4 : Done env 2401 2703 target m mWidY g ⟨47, 47, 20, 4, 0, some 56⟩
  p47_5 : Done env 2401 2703 target m mWidY g ⟨47, 47, 21, 5, 0, some 52⟩
  p47_6 : Done env 2401 2703 target m mWidY g ⟨47, 47, 22, 6, 0, some 35⟩
  p48_1 : Done env 2401 2703 target m mWidY g ⟨48, 49, 19, 1, 0, some 61⟩
  p48_2 : Done env 2401 2703 target m mWidY g ⟨48, 49, 20, 2, 0, some 61⟩
  p48_3 : Done env 2401 2703 target m mWidY g ⟨48, 49, 21, 3, 0, some 58⟩
  p48_4 : Done env 2401 2703 target m mWidY g ⟨48, 49, 22, 4, 0, some 56⟩
  p48_5 : Done env 2401 2703 target m mWidY g ⟨48, 49, 13, 5, 0, some 52⟩
  p48_6 : Done env 2401 2703 target m mWidY g ⟨48, 49, 10, 6, 0, some 35⟩
  p50_1 : Done env 2401 2703 target m mWidY g ⟨50, 51, 21, 1, 0, some 61⟩
  p50_2 : Done env 2401 2703 target m mWidY g ⟨50, 51, 22, 2, 0, some 61⟩
  p50_3 : Done env 2401 2703 target m mWidY g ⟨50, 51, 23, 3, 0, some 58⟩
  p50_4 : Done env 2401 2703 target m mWidY g ⟨50, 51, 15, 4, 0, some 56⟩
  p50_5 : Done env 2401 2703 target m mWidY g ⟨50, 51, 12, 5, 0, some 52⟩
  p50_6 : Done env 2401 2703 target m mWidY g ⟨50, 51, 10, 6, 0, some 35⟩
  p52_1 : Done env 2401 2703 target m mWidY g ⟨52, 52, 22, 1, 0, some 61⟩
  p52_2 : Done env 2401 2703 target m mWidY g ⟨52, 52, 23, 2, 0, some 61⟩
  p52_3 : Done env 2401 2703 target m mWidY g ⟨52, 52, 19, 3, 0, some 58⟩
  p52_4 : Done env 2401 2703 target m mWidY g ⟨52, 52, 14, 4, 0, some 56⟩
  p52_5 : Done env 2401 2703 target m mWidY g ⟨52, 52, 11, 5, 0, some 52⟩
  p52_6 : Done env 2401 2703 target m mWidY g ⟨52, 52, 9, 6, 0, some 35⟩
  p53_1 : Done env 2401 2703 target m mWidY g ⟨53, 53, 23, 1, 0, some 61⟩
  p53_2 : Done env 2401 2703 target m mWidY g ⟨53, 53, 24, 2, 0, some 61⟩
  p53_3 : Done env 2401 2703 target m mWidY g ⟨53, 53, 18, 3, 0, some 58⟩
  p53_4 : Done env 2401 2703 target m mWidY g ⟨53, 53, 13, 4, 0, some 56⟩
  p53_5 : Done env 2401 2703 target m mWidY g ⟨53, 53, 11, 5, 0, some 52⟩
  p53_6 : Done env 2401 2703 target m mWidY g ⟨53, 53, 9, 6, 0, some 35⟩
  p54_1 : Done env 2401 2703 target m mWidY g ⟨54, 54, 24, 1, 0, some 61⟩
  p54_2 : Done env 2401 2703 target m mWidY g ⟨54, 54, 25, 2, 0, some 61⟩
  p54_3 : Done env 2401 2703 target m mWidY g ⟨54, 54, 17, 3, 0, some 58⟩
  p54_4 : Done env 2401 2703 target m mWidY g ⟨54, 54, 13, 4, 0, some 56⟩
  p54_5 : Done env 2401 2703 target m mWidY g ⟨54, 54, 10, 5, 0, some 52⟩
  p54_6 : Done env 2401 2703 target m mWidY g ⟨54, 54, 9, 6, 0, some 35⟩
  p55_1 : Done env 2401 2703 target m mWidY g ⟨55, 55, 25, 1, 0, some 61⟩
  p55_2 : Done env 2401 2703 target m mWidY g ⟨55, 55, 26, 2, 0, some 61⟩
  p55_3 : Done env 2401 2703 target m mWidY g ⟨55, 55, 16, 3, 0, some 58⟩
  p55_4 : Done env 2401 2703 target m mWidY g ⟨55, 55, 13, 4, 0, some 56⟩
  p55_5 : Done env 2401 2703 target m mWidY g ⟨55, 55, 10, 5, 0, some 52⟩
  p55_6 : Done env 2401 2703 target m mWidY g ⟨55, 55, 8, 6, 0, some 35⟩
  p56_1 : Done env 2401 2703 target m mWidY g ⟨56, 56, 26, 1, 0, some 61⟩
  p56_2 : Done env 2401 2703 target m mWidY g ⟨56, 56, 23, 2, 0, some 61⟩
  p56_3 : Done env 2401 2703 target m mWidY g ⟨56, 56, 16, 3, 0, some 58⟩
  p56_4 : Done env 2401 2703 target m mWidY g ⟨56, 56, 12, 4, 0, some 56⟩
  p56_5 : Done env 2401 2703 target m mWidY g ⟨56, 56, 10, 5, 0, some 52⟩
  p56_6 : Done env 2401 2703 target m mWidY g ⟨56, 56, 8, 6, 0, some 35⟩
  p57_1 : Done env 2401 2703 target m mWidY g ⟨57, 57, 27, 1, 0, some 61⟩
  p57_2 : Done env 2401 2703 target m mWidY g ⟨57, 57, 21, 2, 0, some 61⟩
  p57_3 : Done env 2401 2703 target m mWidY g ⟨57, 57, 15, 3, 0, some 58⟩
  p57_4 : Done env 2401 2703 target m mWidY g ⟨57, 57, 12, 4, 0, some 56⟩
  p57_5 : Done env 2401 2703 target m mWidY g ⟨57, 57, 10, 5, 0, some 52⟩
  p57_6 : Done env 2401 2703 target m mWidY g ⟨57, 57, 8, 6, 0, some 35⟩
  p58_1 : Done env 2401 2703 target m mWidY g ⟨58, 58, 28, 1, 0, some 61⟩
  p58_2 : Done env 2401 2703 target m mWidY g ⟨58, 58, 20, 2, 0, some 61⟩
  p58_3 : Done env 2401 2703 target m mWidY g ⟨58, 58, 15, 3, 0, some 58⟩
  p58_4 : Done env 2401 2703 target m mWidY g ⟨58, 58, 12, 4, 0, some 56⟩
  p58_5 : Done env 2401 2703 target m mWidY g ⟨58, 58, 10, 5, 0, some 52⟩
  p58_6 : Done env 2401 2703 target m mWidY g ⟨58, 58, 8, 6, 0, some 35⟩
  p59_1 : Done env 2401 2703 target m mWidY g ⟨59, 59, 29, 1, 0, some 61⟩
  p59_2 : Done env 2401 2703 target m mWidY g ⟨59, 59, 19, 2, 0, some 61⟩
  p59_3 : Done env 2401 2703 target m mWidY g ⟨59, 59, 15, 3, 0, some 58⟩
  p59_4 : Done env 2401 2703 target m mWidY g ⟨59, 59, 12, 4, 0, some 56⟩
  p59_5 : Done env 2401 2703 target m mWidY g ⟨59, 59, 9, 5, 0, some 52⟩
  p59_6 : Done env 2401 2703 target m mWidY g ⟨59, 59, 8, 6, 0, some 35⟩
  p60_1 : Done env 2401 2703 target m mWidY g ⟨60, 60, 30, 1, 0, some 61⟩
  p60_2 : Done env 2401 2703 target m mWidY g ⟨60, 60, 19, 2, 0, some 61⟩
  p60_3 : Done env 2401 2703 target m mWidY g ⟨60, 60, 14, 3, 0, some 58⟩
  p60_4 : Done env 2401 2703 target m mWidY g ⟨60, 60, 11, 4, 0, some 56⟩
  p60_5 : Done env 2401 2703 target m mWidY g ⟨60, 60, 9, 5, 0, some 52⟩
  p60_6 : Done env 2401 2703 target m mWidY g ⟨60, 60, 8, 6, 0, some 35⟩
  p61_1 : Done env 2401 2703 target m mWidY g ⟨61, 61, 28, 1, 0, some 61⟩
  p61_2 : Done env 2401 2703 target m mWidY g ⟨61, 61, 18, 2, 0, some 61⟩
  p61_3 : Done env 2401 2703 target m mWidY g ⟨61, 61, 14, 3, 0, some 58⟩
  p61_4 : Done env 2401 2703 target m mWidY g ⟨61, 61, 11, 4, 0, some 56⟩
  p61_5 : Done env 2401 2703 target m mWidY g ⟨61, 61, 9, 5, 0, some 52⟩
  p61_6 : Done env 2401 2703 target m mWidY g ⟨61, 61, 8, 6, 0, some 35⟩
  p62_1 : Tail env 2401 2703 target m mWidY g 62 62 26 1 0
  p62_2 : Tail env 2401 2703 target m mWidY g 62 62 18 2 0
  p62_3 : Tail env 2401 2703 target m mWidY g 62 62 14 3 0
  p62_4 : Tail env 2401 2703 target m mWidY g 62 62 11 4 0
  p62_5 : Tail env 2401 2703 target m mWidY g 62 62 9 5 0
  p62_6 : Tail env 2401 2703 target m mWidY g 62 62 7 6 0
  p63_1 : Tail env 2401 2703 target m mWidY g 63 63 25 1 0
  p63_2 : Tail env 2401 2703 target m mWidY g 63 63 18 2 0
  p63_3 : Tail env 2401 2703 target m mWidY g 63 63 14 3 0
  p63_4 : Tail env 2401 2703 target m mWidY g 63 63 11 4 0
  p63_5 : Tail env 2401 2703 target m mWidY g 63 63 9 5 0
  p63_6 : Tail env 2401 2703 target m mWidY g 63 63 7 6 0
  p64_1 : Tail env 2401 2703 target m mWidY g 64 69 24 1 0
  p64_2 : Tail env 2401 2703 target m mWidY g 64 69 17 2 0
  p64_3 : Tail env 2401 2703 target m mWidY g 64 69 13 3 0
  p64_4 : Tail env 2401 2703 target m mWidY g 64 69 11 4 0
  p64_5 : Tail env 2401 2703 target m mWidY g 64 69 9 5 0
  p64_6 : Tail env 2401 2703 target m mWidY g 64 69 7 6 0
  p70_1 : Tail env 2401 2703 target m mWidY g 70 74 21 1 0
  p70_2 : Tail env 2401 2703 target m mWidY g 70 74 16 2 0
  p70_3 : Tail env 2401 2703 target m mWidY g 70 74 13 3 0
  p70_4 : Tail env 2401 2703 target m mWidY g 70 74 10 4 0
  p70_5 : Tail env 2401 2703 target m mWidY g 70 74 8 5 0
  p70_6 : Tail env 2401 2703 target m mWidY g 70 74 7 6 0
  p75_1 : Tail env 2401 2703 target m mWidY g 75 79 20 1 0
  p75_2 : Tail env 2401 2703 target m mWidY g 75 79 15 2 0
  p75_3 : Tail env 2401 2703 target m mWidY g 75 79 12 3 0
  p75_4 : Tail env 2401 2703 target m mWidY g 75 79 10 4 0
  p75_5 : Tail env 2401 2703 target m mWidY g 75 79 8 5 0
  p75_6 : Tail env 2401 2703 target m mWidY g 75 79 6 6 0
  p80_1 : Tail env 2401 2703 target m mWidY g 80 900 19 1 0
  p80_2 : Tail env 2401 2703 target m mWidY g 80 900 15 2 0
  p80_3 : Tail env 2401 2703 target m mWidY g 80 900 12 3 0
  p80_4 : Tail env 2401 2703 target m mWidY g 80 900 9 4 0
  p80_5 : Tail env 2401 2703 target m mWidY g 80 900 8 5 0
  p80_6 : Tail env 2401 2703 target m mWidY g 80 900 6 6 0

end
end Koala6978.Mid80.Books
