import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRow3
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryCore2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2b

set_option Elab.async true
-- merged module: Jet4_Subcase2bGood2bDefsB
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bGood2bDefsB

open Koala6978.Jet4.Subcase2bAncillaryDefs (g230Sh0MaxB)
open Koala6978.Jet4.Subcase2bGood2bDefs (Good2bTile tileCovers checkG230Not30Good2bTile)

def g230Not30Good2bTiles : List Good2bTile := [
  ⟨1, 14, 3, 6, 1, 2, 1, 31⟩,
  ⟨15, 28, 3, 6, 1, 2, 1, 31⟩,
  ⟨3, 15, 7, 9, 1, 3, 0, 31⟩,
  ⟨16, 28, 7, 9, 1, 3, 1, 31⟩,
  ⟨29, 42, 3, 6, 1, 2, 1, 31⟩,
  ⟨43, 55, 3, 6, 1, 2, 1, 31⟩,
  ⟨29, 42, 7, 8, 1, 2, 1, 31⟩,
  ⟨29, 42, 9, 9, 1, 2, 1, 31⟩,
  ⟨29, 42, 9, 9, 3, 3, 1, 31⟩,
  ⟨43, 55, 7, 9, 1, 3, 3, 42⟩,
  ⟨4, 16, 10, 13, 1, 2, 1, 31⟩,
  ⟨17, 29, 10, 11, 1, 2, 1, 31⟩,
  ⟨17, 29, 12, 13, 1, 2, 3, 33⟩,
  ⟨4, 16, 10, 13, 3, 4, 1, 31⟩,
  ⟨17, 29, 10, 11, 3, 3, 1, 31⟩,
  ⟨17, 29, 12, 13, 3, 4, 3, 33⟩,
  ⟨6, 17, 14, 16, 1, 3, 3, 37⟩,
  ⟨18, 29, 14, 16, 1, 3, 3, 45⟩,
  ⟨5, 17, 14, 16, 4, 5, 3, 36⟩,
  ⟨18, 29, 14, 16, 4, 5, 3, 45⟩,
  ⟨30, 42, 10, 11, 1, 2, 3, 36⟩,
  ⟨30, 42, 12, 13, 1, 2, 3, 45⟩,
  ⟨43, 55, 10, 13, 1, 2, 3, 51⟩,
  ⟨30, 42, 10, 11, 3, 3, 3, 36⟩,
  ⟨30, 42, 12, 13, 3, 4, 3, 45⟩,
  ⟨43, 55, 10, 13, 3, 4, 3, 51⟩,
  ⟨30, 42, 14, 16, 1, 3, 3, 53⟩,
  ⟨43, 55, 14, 16, 1, 3, 3, 61⟩,
  ⟨30, 42, 14, 16, 4, 5, 3, 53⟩,
  ⟨43, 55, 14, 16, 4, 5, 3, 61⟩,
  ⟨56, 83, 3, 6, 1, 2, 3, 49⟩,
  ⟨56, 83, 7, 9, 1, 3, 3, 57⟩,
  ⟨84, 110, 3, 6, 1, 2, 2, 72⟩,
  ⟨84, 104, 7, 9, 1, 3, 2, 75⟩,
  ⟨56, 76, 10, 11, 1, 2, 3, 62⟩,
  ⟨56, 76, 12, 13, 1, 2, 3, 66⟩,
  ⟨56, 76, 10, 11, 3, 3, 3, 62⟩,
  ⟨56, 76, 12, 13, 3, 4, 3, 66⟩,
  ⟨77, 97, 10, 13, 1, 4, 3, 75⟩,
  ⟨56, 72, 14, 16, 1, 3, 3, 69⟩,
  ⟨73, 81, 14, 16, 1, 2, 3, 77⟩,
  ⟨82, 89, 14, 16, 1, 2, 3, 80⟩,
  ⟨73, 81, 14, 16, 3, 3, 3, 77⟩,
  ⟨82, 89, 14, 16, 3, 3, 3, 80⟩,
  ⟨56, 72, 14, 16, 4, 5, 3, 69⟩,
  ⟨73, 81, 14, 16, 4, 5, 3, 77⟩,
  ⟨82, 89, 14, 16, 4, 5, 3, 80⟩,
  ⟨7, 25, 17, 20, 1, 4, 3, 52⟩,
  ⟨26, 44, 17, 18, 1, 2, 3, 60⟩,
  ⟨26, 44, 19, 20, 1, 2, 3, 65⟩,
  ⟨26, 44, 17, 18, 3, 4, 3, 60⟩,
  ⟨26, 44, 19, 20, 3, 4, 3, 65⟩,
  ⟨9, 26, 21, 23, 1, 4, 3, 65⟩,
  ⟨27, 35, 21, 23, 1, 2, 3, 70⟩,
  ⟨36, 44, 21, 23, 1, 2, 3, 73⟩,
  ⟨27, 35, 21, 23, 3, 4, 3, 70⟩,
  ⟨36, 44, 21, 23, 3, 4, 3, 73⟩,
  ⟨6, 25, 17, 20, 5, 6, 3, 51⟩,
  ⟨26, 44, 17, 18, 5, 6, 3, 60⟩,
  ⟨26, 44, 19, 20, 5, 6, 3, 65⟩,
  ⟨7, 25, 21, 23, 5, 7, 3, 64⟩,
  ⟨26, 35, 21, 23, 5, 6, 3, 70⟩,
  ⟨36, 44, 21, 23, 5, 6, 3, 73⟩,
  ⟨26, 35, 21, 23, 7, 7, 3, 70⟩,
  ⟨36, 44, 21, 23, 7, 7, 3, 73⟩,
  ⟨45, 63, 17, 18, 1, 2, 3, 68⟩,
  ⟨45, 54, 19, 20, 1, 2, 3, 72⟩,
  ⟨55, 63, 19, 20, 1, 2, 3, 76⟩,
  ⟨45, 54, 17, 18, 3, 4, 3, 68⟩,
  ⟨55, 63, 17, 18, 3, 4, 3, 73⟩,
  ⟨45, 54, 19, 20, 3, 4, 3, 72⟩,
  ⟨55, 63, 19, 20, 3, 4, 3, 76⟩,
  ⟨64, 73, 17, 18, 1, 2, 3, 76⟩,
  ⟨74, 82, 17, 18, 1, 2, 3, 80⟩,
  ⟨64, 70, 19, 20, 1, 2, 3, 79⟩,
  ⟨71, 77, 19, 20, 1, 1, 2, 81⟩,
  ⟨71, 77, 19, 19, 2, 2, 3, 81⟩,
  ⟨71, 73, 20, 20, 2, 2, 3, 82⟩,
  ⟨64, 73, 17, 18, 3, 4, 3, 76⟩,
  ⟨74, 82, 17, 18, 3, 4, 3, 80⟩,
  ⟨64, 70, 19, 20, 3, 4, 3, 79⟩,
  ⟨71, 77, 19, 19, 3, 3, 3, 81⟩,
  ⟨71, 73, 20, 20, 3, 3, 3, 82⟩,
  ⟨71, 77, 19, 19, 4, 4, 3, 81⟩,
  ⟨71, 73, 20, 20, 4, 4, 3, 82⟩,
  ⟨45, 51, 21, 22, 1, 2, 3, 75⟩,
  ⟨52, 57, 21, 22, 1, 2, 3, 77⟩,
  ⟨45, 57, 23, 23, 1, 2, 3, 78⟩,
  ⟨58, 64, 21, 22, 1, 1, 2, 79⟩,
  ⟨58, 64, 21, 21, 2, 2, 3, 79⟩,
  ⟨58, 64, 22, 22, 2, 2, 3, 80⟩,
  ⟨65, 70, 21, 22, 1, 1, 2, 81⟩,
  ⟨65, 70, 21, 21, 2, 2, 3, 81⟩,
  ⟨65, 67, 22, 22, 2, 2, 3, 82⟩,
  ⟨58, 62, 23, 23, 1, 2, 3, 82⟩,
  ⟨45, 51, 21, 22, 3, 4, 3, 75⟩,
  ⟨52, 57, 21, 22, 3, 4, 3, 77⟩,
  ⟨45, 57, 23, 23, 3, 4, 3, 78⟩,
  ⟨58, 64, 21, 21, 3, 3, 3, 79⟩,
  ⟨58, 64, 22, 22, 3, 3, 3, 80⟩,
  ⟨58, 64, 21, 21, 4, 4, 3, 79⟩,
  ⟨58, 64, 22, 22, 4, 4, 3, 80⟩,
  ⟨65, 70, 21, 21, 3, 3, 3, 81⟩,
  ⟨65, 67, 22, 22, 3, 3, 3, 82⟩,
  ⟨65, 70, 21, 21, 4, 4, 3, 81⟩,
  ⟨65, 67, 22, 22, 4, 4, 3, 82⟩,
  ⟨58, 62, 23, 23, 3, 4, 3, 82⟩,
  ⟨45, 63, 17, 18, 5, 6, 3, 69⟩,
  ⟨45, 54, 19, 20, 5, 6, 3, 72⟩,
  ⟨55, 63, 19, 20, 5, 6, 3, 76⟩,
  ⟨64, 73, 17, 18, 5, 6, 3, 77⟩,
  ⟨74, 82, 17, 18, 5, 6, 3, 80⟩,
  ⟨64, 70, 19, 20, 5, 6, 3, 79⟩,
  ⟨71, 77, 19, 19, 5, 5, 3, 81⟩,
  ⟨71, 73, 20, 20, 5, 5, 3, 82⟩,
  ⟨71, 77, 19, 19, 6, 6, 3, 81⟩,
  ⟨71, 73, 20, 20, 6, 6, 3, 82⟩,
  ⟨45, 51, 21, 22, 5, 6, 3, 75⟩,
  ⟨52, 57, 21, 22, 5, 6, 3, 77⟩,
  ⟨45, 57, 23, 23, 5, 6, 3, 78⟩,
  ⟨45, 57, 21, 22, 7, 7, 3, 76⟩,
  ⟨45, 57, 23, 23, 7, 7, 3, 78⟩,
  ⟨58, 64, 21, 21, 5, 5, 3, 79⟩,
  ⟨58, 64, 22, 22, 5, 5, 3, 80⟩,
  ⟨58, 64, 21, 21, 6, 6, 3, 79⟩,
  ⟨58, 64, 22, 22, 6, 6, 3, 80⟩,
  ⟨65, 70, 21, 21, 5, 5, 3, 81⟩,
  ⟨65, 67, 22, 22, 5, 5, 3, 82⟩,
  ⟨65, 70, 21, 21, 6, 6, 3, 81⟩,
  ⟨65, 67, 22, 22, 6, 6, 3, 82⟩,
  ⟨58, 62, 23, 23, 5, 6, 3, 82⟩,
  ⟨58, 64, 21, 21, 7, 7, 3, 79⟩,
  ⟨58, 64, 22, 22, 7, 7, 3, 80⟩,
  ⟨65, 70, 21, 21, 7, 7, 3, 81⟩,
  ⟨65, 67, 22, 22, 7, 7, 3, 82⟩,
  ⟨58, 62, 23, 23, 7, 7, 3, 82⟩,
  ⟨11, 22, 24, 27, 1, 3, 3, 72⟩,
  ⟨23, 34, 24, 27, 1, 3, 3, 75⟩,
  ⟨10, 22, 24, 27, 4, 5, 3, 72⟩,
  ⟨23, 34, 24, 27, 4, 5, 3, 75⟩,
  ⟨13, 22, 28, 30, 1, 2, 3, 79⟩,
  ⟨23, 32, 28, 29, 1, 2, 3, 81⟩,
  ⟨13, 22, 28, 30, 3, 3, 3, 79⟩,
  ⟨23, 32, 28, 29, 3, 3, 3, 81⟩,
  ⟨12, 22, 28, 30, 4, 5, 3, 79⟩,
  ⟨23, 32, 28, 29, 4, 5, 3, 81⟩,
  ⟨35, 46, 24, 25, 1, 3, 3, 77⟩,
  ⟨35, 40, 26, 27, 1, 2, 3, 80⟩,
  ⟨41, 46, 26, 26, 1, 2, 3, 81⟩,
  ⟨35, 40, 26, 27, 3, 3, 3, 80⟩,
  ⟨41, 46, 26, 26, 3, 3, 3, 81⟩,
  ⟨47, 52, 24, 25, 1, 2, 3, 80⟩,
  ⟨53, 58, 24, 24, 1, 2, 3, 81⟩,
  ⟨47, 52, 24, 25, 3, 3, 3, 80⟩,
  ⟨53, 58, 24, 24, 3, 3, 3, 81⟩,
  ⟨35, 46, 24, 25, 4, 5, 3, 77⟩,
  ⟨35, 40, 26, 27, 4, 5, 3, 80⟩,
  ⟨41, 46, 26, 26, 4, 5, 3, 81⟩,
  ⟨47, 52, 24, 25, 4, 5, 3, 80⟩,
  ⟨53, 58, 24, 24, 4, 5, 3, 81⟩,
  ⟨9, 21, 24, 27, 6, 7, 3, 72⟩,
  ⟨22, 33, 24, 27, 6, 7, 3, 75⟩,
  ⟨8, 20, 24, 27, 8, 9, 3, 72⟩,
  ⟨21, 33, 24, 27, 8, 9, 3, 75⟩,
  ⟨11, 21, 28, 30, 6, 7, 3, 79⟩,
  ⟨10, 21, 28, 29, 8, 8, 3, 79⟩,
  ⟨11, 15, 30, 30, 8, 8, 3, 82⟩,
  ⟨22, 32, 28, 29, 6, 8, 3, 81⟩,
  ⟨10, 21, 28, 29, 9, 9, 3, 79⟩,
  ⟨10, 15, 30, 30, 9, 10, 3, 81⟩,
  ⟨22, 32, 28, 29, 9, 9, 3, 81⟩,
  ⟨34, 46, 24, 25, 6, 7, 3, 77⟩,
  ⟨34, 40, 26, 27, 6, 7, 3, 80⟩,
  ⟨41, 46, 26, 26, 6, 7, 3, 81⟩,
  ⟨47, 52, 24, 25, 6, 7, 3, 80⟩,
  ⟨53, 58, 24, 24, 6, 7, 3, 82⟩,
  ⟨34, 46, 24, 25, 8, 8, 3, 77⟩,
  ⟨34, 40, 26, 27, 8, 9, 3, 80⟩,
  ⟨41, 46, 26, 26, 8, 8, 3, 81⟩,
  ⟨47, 52, 24, 25, 8, 8, 3, 80⟩,
  ⟨53, 58, 24, 24, 8, 8, 3, 82⟩
]

private theorem g230Not30Good2bTiles_ok_c0 : ((g230Not30Good2bTiles.drop 0).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c6 : ((g230Not30Good2bTiles.drop 6).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c12 : ((g230Not30Good2bTiles.drop 12).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c18 : ((g230Not30Good2bTiles.drop 18).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c24 : ((g230Not30Good2bTiles.drop 24).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c30 : ((g230Not30Good2bTiles.drop 30).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c36 : ((g230Not30Good2bTiles.drop 36).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c42 : ((g230Not30Good2bTiles.drop 42).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c48 : ((g230Not30Good2bTiles.drop 48).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c54 : ((g230Not30Good2bTiles.drop 54).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c60 : ((g230Not30Good2bTiles.drop 60).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c66 : ((g230Not30Good2bTiles.drop 66).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c72 : ((g230Not30Good2bTiles.drop 72).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c78 : ((g230Not30Good2bTiles.drop 78).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c84 : ((g230Not30Good2bTiles.drop 84).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c90 : ((g230Not30Good2bTiles.drop 90).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c96 : ((g230Not30Good2bTiles.drop 96).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c102 : ((g230Not30Good2bTiles.drop 102).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c108 : ((g230Not30Good2bTiles.drop 108).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c114 : ((g230Not30Good2bTiles.drop 114).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c120 : ((g230Not30Good2bTiles.drop 120).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c126 : ((g230Not30Good2bTiles.drop 126).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c132 : ((g230Not30Good2bTiles.drop 132).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c138 : ((g230Not30Good2bTiles.drop 138).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c144 : ((g230Not30Good2bTiles.drop 144).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c150 : ((g230Not30Good2bTiles.drop 150).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c156 : ((g230Not30Good2bTiles.drop 156).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c162 : ((g230Not30Good2bTiles.drop 162).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c168 : ((g230Not30Good2bTiles.drop 168).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c174 : ((g230Not30Good2bTiles.drop 174).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
private theorem g230Not30Good2bTiles_ok_c180 : ((g230Not30Good2bTiles.drop 180).take 6).all checkG230Not30Good2bTile = true := by decide +kernel
theorem g230Not30Good2bTiles_ok : g230Not30Good2bTiles.all checkG230Not30Good2bTile = true := by
  have h0 : (g230Not30Good2bTiles.drop 0).all checkG230Not30Good2bTile = true := by
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 0), List.all_append, g230Not30Good2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 6 + 0 = 6 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 6), List.all_append, g230Not30Good2bTiles_ok_c6, Bool.true_and, List.drop_drop, show 6 + 6 = 12 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 12), List.all_append, g230Not30Good2bTiles_ok_c12, Bool.true_and, List.drop_drop, show 6 + 12 = 18 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 18), List.all_append, g230Not30Good2bTiles_ok_c18, Bool.true_and, List.drop_drop, show 6 + 18 = 24 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 24), List.all_append, g230Not30Good2bTiles_ok_c24, Bool.true_and, List.drop_drop, show 6 + 24 = 30 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 30), List.all_append, g230Not30Good2bTiles_ok_c30, Bool.true_and, List.drop_drop, show 6 + 30 = 36 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 36), List.all_append, g230Not30Good2bTiles_ok_c36, Bool.true_and, List.drop_drop, show 6 + 36 = 42 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 42), List.all_append, g230Not30Good2bTiles_ok_c42, Bool.true_and, List.drop_drop, show 6 + 42 = 48 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 48), List.all_append, g230Not30Good2bTiles_ok_c48, Bool.true_and, List.drop_drop, show 6 + 48 = 54 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 54), List.all_append, g230Not30Good2bTiles_ok_c54, Bool.true_and, List.drop_drop, show 6 + 54 = 60 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 60), List.all_append, g230Not30Good2bTiles_ok_c60, Bool.true_and, List.drop_drop, show 6 + 60 = 66 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 66), List.all_append, g230Not30Good2bTiles_ok_c66, Bool.true_and, List.drop_drop, show 6 + 66 = 72 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 72), List.all_append, g230Not30Good2bTiles_ok_c72, Bool.true_and, List.drop_drop, show 6 + 72 = 78 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 78), List.all_append, g230Not30Good2bTiles_ok_c78, Bool.true_and, List.drop_drop, show 6 + 78 = 84 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 84), List.all_append, g230Not30Good2bTiles_ok_c84, Bool.true_and, List.drop_drop, show 6 + 84 = 90 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 90), List.all_append, g230Not30Good2bTiles_ok_c90, Bool.true_and, List.drop_drop, show 6 + 90 = 96 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 96), List.all_append, g230Not30Good2bTiles_ok_c96, Bool.true_and, List.drop_drop, show 6 + 96 = 102 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 102), List.all_append, g230Not30Good2bTiles_ok_c102, Bool.true_and, List.drop_drop, show 6 + 102 = 108 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 108), List.all_append, g230Not30Good2bTiles_ok_c108, Bool.true_and, List.drop_drop, show 6 + 108 = 114 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 114), List.all_append, g230Not30Good2bTiles_ok_c114, Bool.true_and, List.drop_drop, show 6 + 114 = 120 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 120), List.all_append, g230Not30Good2bTiles_ok_c120, Bool.true_and, List.drop_drop, show 6 + 120 = 126 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 126), List.all_append, g230Not30Good2bTiles_ok_c126, Bool.true_and, List.drop_drop, show 6 + 126 = 132 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 132), List.all_append, g230Not30Good2bTiles_ok_c132, Bool.true_and, List.drop_drop, show 6 + 132 = 138 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 138), List.all_append, g230Not30Good2bTiles_ok_c138, Bool.true_and, List.drop_drop, show 6 + 138 = 144 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 144), List.all_append, g230Not30Good2bTiles_ok_c144, Bool.true_and, List.drop_drop, show 6 + 144 = 150 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 150), List.all_append, g230Not30Good2bTiles_ok_c150, Bool.true_and, List.drop_drop, show 6 + 150 = 156 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 156), List.all_append, g230Not30Good2bTiles_ok_c156, Bool.true_and, List.drop_drop, show 6 + 156 = 162 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 162), List.all_append, g230Not30Good2bTiles_ok_c162, Bool.true_and, List.drop_drop, show 6 + 162 = 168 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 168), List.all_append, g230Not30Good2bTiles_ok_c168, Bool.true_and, List.drop_drop, show 6 + 168 = 174 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 174), List.all_append, g230Not30Good2bTiles_ok_c174, Bool.true_and, List.drop_drop, show 6 + 174 = 180 by rfl]
    rw [← List.take_append_drop 6 (g230Not30Good2bTiles.drop 180), List.all_append, g230Not30Good2bTiles_ok_c180, Bool.true_and]
    decide +kernel
  simpa using h0


private theorem g230Not30Good2bTiles_cover_fast :
    Koala6978.Jet4.Subcase2bAncillaryDefs.checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      g230Not30Good2bTiles 29 (fun j => min (g230Sh0MaxB j) (229 - 7 * j)) false = true := by
  decide +kernel

theorem g230Not30Good2bTiles_cover :
    (List.range 29).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := min (g230Sh0MaxB j) (229 - 7 * j)
        (List.range (bhi + 1 - blo)).all (fun db =>
          g230Not30Good2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by
  rw [List.all_eq_true]; intro j0 hj0
  rw [List.all_eq_true]; intro t0 ht0
  rw [List.all_eq_true]; intro db hdb
  rw [List.mem_range] at hj0 ht0 hdb
  try dsimp only at ht0 hdb ⊢
  set blo := max 1 ((j0 + 3 - (t0 + 1) + 1) / 2)
  rcases Koala6978.Jet4.Subcase2bAncillaryDefs.checkTileCoverJT_point (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      g230Not30Good2bTiles 29 (fun j => min (g230Sh0MaxB j) (229 - 7 * j)) false
      g230Not30Good2bTiles_cover_fast (b := blo + db) hj0 ht0 (by omega) (by omega) with
    ⟨hfalse, _⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · exact absurd hfalse (by decide)
  · rw [List.any_eq_true]
    exact ⟨T, hTm, by unfold tileCovers; exact decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

end Koala6978.Jet4.Subcase2bGood2bDefsB

end

-- merged module: Jet4_Subcase2bGood2bDispatch
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

/-!
# `GoodSurface2b`-Exporting Factor Dispatchers (`Jet4_Subcase2bGood2bDispatch`)

Upgrades all 6 `B_24K1`-outputting factor dispatchers (`PR0_fast`, `K_200`, `m0` in `R3`,
`G230_p ∩ B_8K30`, `P30_np`, `G230 \ B_8K30`) to export a pairwise-disjoint per-surface
partition `(Γ_keep, S_keep, Γ₂)` satisfying `GoodSurface2b hm W (Γ₂ W)` on EVERY `W ∈ S_keep`
with `2 ≤ (Γ₂ W).card`, matching `Jet4_Subcase2bGood2bDefs` bit-for-bit!
-/

namespace Koala6978.Jet4.Subcase2bGood2bDispatch

noncomputable section

open Polynomial Finset
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend OrderAt atJet)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant markIdeal
  intersectionIdeal divisorIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen GoodSurface2b
  height_comap_genToGeo_eq orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mem_symPow
  orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge orderAtPrimeGen_zero_of_not_mem)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2b5D (bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_cov
  bkk_4cut_gen_5D_enext_cov GlobalDim2Cont globalDim2Cont_card_le)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp
  mainSharedCostEnx pureSingCost)
open Koala6978.Jet4.Subcase2bSing (pure_sing_bound_77 continued_marks_tw10b_77
  continued_marks_tw10b_sym3_76)
open Koala6978.Jet4.Subcase2bSingRung (not_isGeoKeptSurface_cut_rung)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncAux (exists_basis_cut_of_not_kept_tw)
open Koala6978.Jet4.Subcase2bAncillaryCore (minPrimes_card_le_mul_b
  orderAt_one_of_atJet_zero_core kept_pr0_factor_shape kept_g230_factor_shape
  exists_cut_of_bank_weff1 exists_cut_of_not_kept_bank)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (kept_p8k30_factor_shape)
open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ)
open Koala6978.Jet4.Subcase2bGood2b (desc_of_minPrime_pair goodSurface2b_of_witness_le500 sing_keep_good2b_bound_76)
open Koala6978.Jet4.Subcase2bGood2bDefs
open Koala6978.Jet4.Subcase2bGood2bDefsB
open scoped BigOperators Classical

/-! ### Section 1: Disjoint Surface Partition & Minimal-Prime Helpers -/

private theorem isRelPrime_toGeneric_core {f Q : Row 4} (hf : Irreducible f) (hndvd : ¬ f ∣ Q) :
    IsRelPrime (toGeneric f) (toGeneric Q) := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hf.ne_zero
    (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
  intro r hrf hrq hr
  obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
  have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
    apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
  rcases hf.dvd_iff.mp (had hrf) with hu | hass
  · exact ha.not_isUnit hu
  · exact hndvd (hass.dvd.trans (had hrq))

private theorem not_dvd_separant_core {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  intro ⟨R, hR⟩
  have hsep_ne : separant F ≠ 0 := Koala6978.Jet4.Subcase2bSing.separant_ne_zero_of_t_pos ht1 ht_lt
  have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
  dsimp only [shape] at h1 hdeg ht1 ⊢; omega

private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q) {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
    (intersectionIdeal F Q).IsMinimalPrime W := by
  have hle : intersectionIdeal F Q ≤ W := by
    rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption
  obtain ⟨P, hPm, hPW⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel := isRelPrime_toGeneric_core hF hndvd
  have hPht : P.height = 2 := K1_13_6_1_2.pair_height
    (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel hPm
  have hPeq : P = W := by
    have : P.IsPrime := hPm.isPrime; have : W.IsPrime := hWp
    by_contra hne
    have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hPW hne)
    rw [hPht, hWht] at hlt; exact lt_irrefl _ hlt
  rwa [← hPeq]

/-- Partition `Γ_in` across a finite surface set `S` into pairwise-disjoint `Γ₂ W` with
    `Γ_in = S.biUnion Γ₂` and `∀ W ∈ S, ∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))`. -/
theorem partition_surfaces_disj {Γ_in : Finset K} {s : K → Polynomial K}
    (S : Finset (Ideal GeoJets))
    (hcov : ∀ γ ∈ Γ_in, ∃ W ∈ S, W ≤ markIdeal (extend (s γ))) :
    ∃ Γ₂ : Ideal GeoJets → Finset K,
      (S : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_in = S.biUnion Γ₂ ∧
      ∀ W ∈ S, Γ₂ W ⊆ Γ_in ∧ ∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ)) := by
  classical
  let pickW : K → Ideal GeoJets := fun γ =>
    if h : ∃ W ∈ S, W ≤ markIdeal (extend (s γ)) then Classical.choose h else ⊥
  let Γ₂ : Ideal GeoJets → Finset K := fun W => Γ_in.filter fun γ => pickW γ = W
  refine ⟨Γ₂, ?_, ?_, ?_⟩
  · intro W₁ _ W₂ _ hne
    change Disjoint (Γ₂ W₁) (Γ₂ W₂)
    rw [Finset.disjoint_left]; intro γ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · ext γ; simp only [Finset.mem_biUnion, Γ₂, Finset.mem_filter]
    constructor
    · intro hγ
      have hex := hcov γ hγ
      refine ⟨pickW γ, ?_, hγ, rfl⟩
      dsimp only [pickW]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).1
    · rintro ⟨_, _, hγ, _⟩; exact hγ
  · intro W _
    refine ⟨Finset.filter_subset _ _, fun γ hγ => ?_⟩
    have hf := Finset.mem_filter.mp hγ
    have hex := hcov γ hf.1
    have heq : pickW γ = W := hf.2
    dsimp only [pickW] at heq; rw [dite_eq_left hex] at heq
    rw [← heq]; exact (Classical.choose_spec hex).2

/-- **Hochster–Huneke Symbolic-Power-3 Lifting (`mem_pow3_of_pow_mul_mem_U_of_kept`):**
    If `IsKeptSurface B W`, `toGeneric F ∈ W`, `toGeneric (separant F) ∉ W`, and
    `toGen (F ^ k * Q₁) ∈ B.U r` with `k + 6 ≤ r - B.shift`, then
    `toGen Q₁ ∈ (W.comap genToGeo) ^ 3`! -/
theorem mem_pow3_of_pow_mul_mem_U_of_kept {Γ : Finset K} {s : K → Polynomial K}
    {B : Bank4Data Γ s} {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    (hkept : IsKeptSurface B W)
    {F Q₁ : Row 4} (hF0 : F ≠ 0) (hQ₁0 : Q₁ ≠ 0)
    (hsepW : toGeneric (separant F) ∉ W)
    {r k : ℕ} (hr : r ∈ Finset.Icc (B.shift + 1) B.maxOrder) (hk6 : k + 6 ≤ r - B.shift)
    (hU : toGen (F ^ k * Q₁) ∈ B.U r) :
    toGen Q₁ ∈ (W.comap genToGeo) ^ 3 := by
  let P := W.comap genToGeo
  have : W.IsPrime := hWp
  have : P.IsPrime := Ideal.comap_isPrime genToGeo W
  have hPht : P.height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
  have htoGen_inj : Function.Injective toGen :=
    MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  have hFg0 : toGen F ≠ 0 := fun h => hF0 (htoGen_inj (h.trans (map_zero _).symm))
  have hQg0 : toGen Q₁ ≠ 0 := fun h => hQ₁0 (htoGen_inj (h.trans (map_zero _).symm))
  have hmem_sym := hkept r hr (toGen (F ^ k * Q₁)) hU ‹P.IsPrime›
  have hord_ge : r - B.shift ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen P (toGen (F ^ k * Q₁)) :=
    orderAtPrimeGen_ge_of_mem_symPow P (r - B.shift) _
      (by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero k hFg0) hQg0) hmem_sym
  have hsep_notP : toGen (separant F) ∉ P := fun h =>
    hsepW (by simpa [P, Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen] using h)
  have hsep_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
    change MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F) =
      MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.pderiv (3 : Fin 4) F)
    rw [MvPolynomial.pderiv_map]
  have hsep_ne0 : MvPolynomial.pderiv (3 : Fin 4) (toGen F) ≠ 0 := fun h =>
    hsep_notP (by rw [← hsep_eq, h]; exact P.zero_mem)
  have hordF_le : Koala6978.Jet4.Subcase2b.orderAtPrimeGen P (toGen F) ≤ 1 := by
    have hp := orderAtPrimeGen_pderiv_ge P (3 : Fin 4) hFg0 hsep_ne0
    rw [hsep_eq, orderAtPrimeGen_zero_of_not_mem P hsep_notP] at hp; omega
  have hord_pow : ∀ m, Koala6978.Jet4.Subcase2b.orderAtPrimeGen P ((toGen F) ^ m) =
      m * Koala6978.Jet4.Subcase2b.orderAtPrimeGen P (toGen F) := by
    intro m; induction m with
    | zero =>
      simp only [pow_zero, zero_mul]
      exact orderAtPrimeGen_zero_of_not_mem P (Ideal.IsPrime.one_notMem ‹P.IsPrime›)
    | succ m ih =>
      rw [pow_succ, orderAtPrimeGen_mul P hPht (pow_ne_zero m hFg0) hFg0, ih, Nat.succ_mul]
  rw [map_mul, map_pow, orderAtPrimeGen_mul P hPht (pow_ne_zero k hFg0) hQg0, hord_pow] at hord_ge
  have hordQ6 : 6 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen P (toGen Q₁) := by
    have hkm : k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen P (toGen F) ≤ k := by nlinarith
    omega
  have hsym6 : Koala6978.Jet4.Subcase2bCore.MemSymbolicPower P 6 (toGen Q₁) :=
    Ideal.pow_le_pow_right hordQ6 (orderAtPrimeGen_mem_symPow P (toGen Q₁))
  have : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
  have : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  exact Koala6978.Jet4.AlgGeo.symbolic_power_subset_power_local K1.p (h := 2) (r := 3)
    (by decide) (by rw [hPht]; exact le_rfl) hsym6

/-! ### Section 2: Core `GoodSurface2b` BVP & ENX Engines (`bvpGood2bCost` & `enxGood2bCost`) -/

/-- Exact BVP `GoodSurface2b`-exporting factor engine matching `bvpGood2bCost`!
    Handles BOTH `c1 == c_out` (single merged BKK call) and `c1 ≠ c_out` (two BKK calls),
    AND exports a pairwise-disjoint `(Γ_keep, S_keep, Γ₂)` partition with `GoodSurface2b`
    on EVERY `W ∈ S_keep` with `2 ≤ (Γ₂ W).card`! -/
theorem g230_bvp_good2b_bound_76 {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    (hBout_box : B_out.box = ⟨32160, 13920, 4320⟩) (hBout_sh : B_out.shift = 1)
    {c1 : BJHCap} {l1 deg_cont extraSingCost : ℕ} (addQ230Hi addDim2 : Bool)
    (keepSepPred : Ideal GeoJets → Prop)
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hl1 : 1 ≤ l1)
    {F Q₁ Q_bad Q_cont : Row 4} (hF : Irreducible F) (hproper₁ : ¬ F ∣ Q₁) (hproper_cont : ¬ F ∣ Q_cont)
    (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    (hQcont_b : (shape Q_cont).b ≤ deg_cont)
    (hQcont_of : ∀ W ∈ (intersectionIdeal F Q₁).minimalPrimesFinset, toGeneric Q_bad ∈ W → toGeneric Q_cont ∈ W)
    (hQbad_c1 : (shape Q_bad).b ≤ c1.1 ∧ (shape Q_bad).j ≤ c1.2.1)
    (hQbad_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_bad (extend (s γ)) 1)
    (hQ230_box : addQ230Hi = true → InBox (shape Q_bad) ⟨308, 129, 43⟩)
    (hQ230_on : addQ230Hi = true → ∀ γ ∈ Γ_F, atJet Q_bad (extend (s γ)) = 0)
    (BadPairs_sep : Finset (Row 4 × Row 4))
    (hBad_sep_ok : ∀ pq ∈ BadPairs_sep, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2_sep : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs_sep)
    (hBad_sep_in : ∀ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      IsGeoKeptSurface B_out W → keepSepPred W → (addQ230Hi = true → toGeneric Q_bad ∈ W) →
      (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_sep, intersectionIdeal pq.1 pq.2 ≤ W)
    (hExtraSing : ∀ Γ_x : Finset K, Γ_x ⊆ Γ_F →
      (∀ γ ∈ Γ_x, atJet (separant F) (extend (s γ)) = 0) →
      (∀ γ ∈ Γ_x, ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
        IsGeoKeptSurface B_out W ∧ ¬ keepSepPred W ∧ W ≤ markIdeal (extend (s γ))) →
      Γ_x.card ≤ extraSingCost)
    (BadPairs_reg : Finset (Row 4 × Row 4))
    (hBad_reg_ok : ∀ pq ∈ BadPairs_reg, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2_reg : addDim2 = false → ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs_reg)
    (hBad_reg_dim2 : addDim2 = true → ∑ pq ∈ BadPairs_reg, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * c1.1)
    (hBad_reg : ∀ W ∈ (intersectionIdeal F Q₁).minimalPrimesFinset,
      IsGeoKeptSurface B_out W → Invariant F W → toGeneric Q_bad ∈ W →
      toGeneric (separant F) ∉ W → (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∃ pq ∈ BadPairs_reg, intersectionIdeal pq.1 pq.2 ≤ W ∧
        (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 120) (hj1_cap : j1 ≤ 45) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ bvpGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2 deg_cont addQ230Hi addDim2 + extraSingCost ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hb1 : 1 ≤ b1 := (by omega : 1 ≤ (shape F).b).trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  let c_out : BJHCap := (32160, 13920, 0)
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
  let p_f : Shape := ⟨pb, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hF_pf : InBox (shape F) p_f := ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
  have hprod_lt : p_f.b * c1.1 < K1.p := by
    have h1 : p_f.b ≤ 120 := by dsimp [p_f, pb]; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) (by decide)
  -- Partition `Γ_F` into singular (`atJet (separant F) = 0`) and regular (`atJet (separant F) ≠ 0`)!
  let Γ_F_sep := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_F_reg := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  -- PART A: Singular marks `Γ_F_sep` → `S_keep_sep`!
  let AllSep := (intersectionIdeal F (separant F)).minimalPrimesFinset
  let S_keep_sep_raw := AllSep.filter fun W => IsGeoKeptSurface B_out W ∧ keepSepPred W
  let S_keep_sep := S_keep_sep_raw.filter fun W => ∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))
  let S_sing_out := AllSep.filter fun W => ¬ IsGeoKeptSurface B_out W
  let S_sing_extra := AllSep.filter fun W => IsGeoKeptSurface B_out W ∧ ¬ keepSepPred W
  let Γ_sep_in := Γ_F_sep.filter fun γ => ∃ W ∈ S_keep_sep, W ≤ markIdeal (extend (s γ))
  let Γ_sing_rem := Γ_F_sep \ Γ_sep_in
  let Γ_sing_extra := Γ_sing_rem.filter fun γ => ∃ W ∈ S_sing_extra, W ≤ markIdeal (extend (s γ))
  let Γ_sing_out := Γ_sing_rem \ Γ_sing_extra
  have hsing_extra_card : Γ_sing_extra.card ≤ extraSingCost :=
    hExtraSing Γ_sing_extra ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
      (fun γ hγ => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1)).2)
      (fun γ hγ => by
        obtain ⟨W, hWe, hWle⟩ := (Finset.mem_filter.mp hγ).2
        have hWf := Finset.mem_filter.mp hWe
        exact ⟨W, hWf.1, hWf.2.1, hWf.2.2, hWle⟩)
  have hsing_out_card : Γ_sing_out.card ≤ pureSingCost b1 j1 t1 c0 c_out 2 1 := by
    refine pure_sing_bound_77 hm (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans hsub)))
      hF hF_box ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ))))
      (fun γ hγ => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ))).2)
      ⟨by decide, by decide⟩ rfl (l_cut := 2) (multW := 1) (by decide) le_rfl
      S_sing_out (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγe := Finset.mem_sdiff.mp hγ
        have hγd := Finset.mem_sdiff.mp hγe.1
        have hγs := Finset.mem_filter.mp hγd.1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγs.1)
          · exact K1_13_6_1.mem_markIdeal.mpr hγs.2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        refine ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk => ?_⟩, hWle⟩
        by_cases hkp : keepSepPred W
        · exact hγd.2 (Finset.mem_filter.mpr ⟨hγd.1, W, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk, hkp⟩, ⟨γ, hγs.1, hWle⟩⟩, hWle⟩)
        · exact hγe.2 (Finset.mem_filter.mpr ⟨hγe.1, W, Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk, hkp⟩, hWle⟩))
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        rw [hBout_box] at hQb; rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ))))⟩)
  obtain ⟨Γ_keep_sep, hks_sub, hks_card, hks_good⟩ :=
    sing_keep_good2b_bound_76 hm ((Finset.filter_subset _ Γ_F_sep).trans ((Finset.filter_subset _ Γ_F).trans hsub))
      hF hF_box ht1 hb1 hj3 ht1_ge h3t1 hb1_cap hj1_cap
      S_keep_sep ((Finset.filter_subset _ S_keep_sep_raw).trans (Finset.filter_subset _ AllSep))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      BadPairs_sep hBad_sep_ok
      (fun γ hγ => hnot_g2_sep γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_sep hγ)))
      addQ230Hi Q_bad hQ230_box
      (fun ha γ hγ => hQ230_on ha γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_sep hγ)))
      (fun W hW hq g hg hsep hinv => by
        have hWf := Finset.mem_filter.mp hW
        have hWr := Finset.mem_filter.mp hWf.1
        exact hBad_sep_in W hWr.1 hWr.2.1 hWr.2.2 hq hWf.2 g hg hsep hinv)
  -- PART B: Regular marks `Γ_F_reg` → `S_good_Q₁` (`toGeneric (separant F) ∉ W` automatically on hit surfaces!)
  let AllQ1 := (intersectionIdeal F Q₁).minimalPrimesFinset
  let S_good_Q₁ := AllQ1.filter fun W =>
    IsGeoKeptSurface B_out W ∧ Invariant F W ∧ toGeneric Q_bad ∈ W ∧
    toGeneric (separant F) ∉ W ∧ ∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))
  let Γ_reg_good := Γ_F_reg.filter fun γ => ∃ W ∈ S_good_Q₁, W ≤ markIdeal (extend (s γ))
  let Γ_reg_bad := Γ_F_reg \ Γ_reg_good
  -- Bound `Γ_reg_bad` matching `main` in `bvpGood2bCost`!
  have hreg_bad_card : Γ_reg_bad.card ≤
      if c1 == c_out then
        mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
        bvpTerm c0 c1 c2 c3p c4b 1 +
        (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
        cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1)
      else
        mainSharedCostBvp c0 c1 c2 c_out c4b l1 2 +
        (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
        cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (2 - 1)) +
        mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
        bvpTerm c0 c1 c2 c3p c4b 1 +
        (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
        cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1) := by
    by_cases hceq : (c1 == c_out) = true
    · rw [ite_eq_left hceq]
      -- Single merged `bkk_4cut_gen_5D_bvp` call with `c3_nk = c1 = c_out, lZ = 1, includeInv = true, hasS0 = true`!
      have hc1_eq_out : c1 = c_out := by simpa using hceq
      have hb := bkk_4cut_gen_5D_bvp
        (hm.mono (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans hsub)))
        F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
        (fun γ hγ => hon γ (Finset.filter_subset _ _ (Finset.sdiff_subset hγ)))
        Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
        true true false
        (fun γ hγ => hQ₁ord γ (Finset.filter_subset _ _ (Finset.sdiff_subset hγ))
          (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2)
        hprod_lt (c1.1, c1.2.1, 0) ⟨by simp, hc1_ch⟩ rfl hc1_pos (lZ := 1) le_rfl
        S_good_Q₁ (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (by simp)
        (fun γ hγ W hW hWle =>
          (Finset.mem_sdiff.mp hγ).2 (show γ ∈ Γ_reg_good from Finset.mem_filter.mpr ⟨Finset.sdiff_subset hγ, W, hW, hWle⟩))
        (fun _ => F)
        (fun W hWm _ ⟨γ, hγ, hWle⟩ =>
          ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
            fun hsepW => (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
            fun γ' hγ' _ => ⟨hon γ' (Finset.filter_subset _ _ (Finset.sdiff_subset hγ')),
              (Finset.mem_filter.mp (Finset.sdiff_subset hγ')).2⟩⟩)
        (fun W hWm hWnot ⟨γ₀, hγ₀, hWle₀⟩ _ => by
          have hsepNot : toGeneric (separant F) ∉ W := fun h =>
            (Finset.mem_filter.mp (Finset.sdiff_subset hγ₀)).2 (K1_13_6_1.mem_markIdeal.mp (hWle₀ h))
          by_cases hk : IsGeoKeptSurface B_out W
          · by_cases hinv : Invariant F W
            · have hnq : toGeneric Q_bad ∉ W := fun hq =>
                hWnot (Finset.mem_filter.mpr ⟨hWm, hk, hinv, hq, hsepNot,
                  ⟨γ₀, Finset.filter_subset _ _ (Finset.sdiff_subset hγ₀), hWle₀⟩⟩)
              exact Or.inl ⟨rfl, Q_bad, hQbad_c1.1, hQbad_c1.2, hnq, fun γ hγ _ =>
                hQbad_ord γ (Finset.filter_subset _ _ (Finset.sdiff_subset hγ))
                  (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2⟩
            · exact Or.inr ⟨rfl, rfl, hinv⟩
          · obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hk
            rw [hBout_box] at hQb; rw [hBout_sh] at hQord
            have hQb1 : (shape Q_Z).b ≤ c1.1 := by rw [hc1_eq_out]; exact hQb.1
            have hQb2 : (shape Q_Z).j ≤ c1.2.1 := by rw [hc1_eq_out]; exact hQb.2.1
            exact Or.inl ⟨rfl, Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => by
              have ho := hQord γ (hsub (Finset.filter_subset _ _ (Finset.sdiff_subset hγ)))
              exact fun m hm => (by decide : 1 ≤ 2).trans (ho m hm)⟩)
      dsimp only [p_f] at hb
      rw [hc1_eq] at hb
      simp only [↓reduceIte, Bool.not_false, Bool.true_and, Nat.sub_self,
        max_eq_left (Nat.zero_le _), mul_one, decide_eq_true_eq] at hb
      exact hb
    · rw [ite_eq_right hceq]
      -- Two-call split: `Γ_nk_out` (`¬ IsGeoKeptSurface`) + `Γ_ni_q` (`IsGeoKeptSurface ∧ (¬ Inv ∨ Q_cont ∉ W)`)!
      let S_kept_Q₁ := AllQ1.filter fun W => IsGeoKeptSurface B_out W
      let S_ni_q := S_kept_Q₁.filter fun W => ¬ Invariant F W ∨ toGeneric Q_bad ∉ W
      let Γ_ni_q := Γ_reg_bad.filter fun γ => ∃ W ∈ S_ni_q, W ≤ markIdeal (extend (s γ))
      let Γ_nk_out := Γ_reg_bad \ Γ_ni_q
      have hnk_card : Γ_nk_out.card ≤
          mainSharedCostBvp c0 c1 c2 c_out c4b l1 2 +
          (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
          cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (2 - 1)) := by
        have hb := bkk_4cut_gen_5D_bvp (Γ := Γ_nk_out)
          (hm.mono (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ Γ_F).trans hsub))))
          F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
          (fun γ hγ => hon γ (Finset.filter_subset _ Γ_F (Finset.sdiff_subset (Finset.sdiff_subset hγ))))
          Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
          false true false
          (fun γ hγ => hQ₁ord γ (Finset.filter_subset _ Γ_F (Finset.sdiff_subset (Finset.sdiff_subset hγ)))
            (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ))).2)
          hprod_lt c_out ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (lZ := 2) (by decide)
          S_kept_Q₁ (by simp) (by simp)
          (fun γ hγ W hWk hWle => by
            have hγd := Finset.mem_sdiff.mp hγ
            have hγr := Finset.mem_sdiff.mp hγd.1
            have hsepNot : toGeneric (separant F) ∉ W := fun h =>
              (Finset.mem_filter.mp hγr.1).2 (K1_13_6_1.mem_markIdeal.mp (hWle h))
            by_cases hgood : Invariant F W ∧ toGeneric Q_bad ∈ W
            · exact hγr.2 (show γ ∈ Γ_reg_good from Finset.mem_filter.mpr ⟨hγr.1, W,
                show W ∈ S_good_Q₁ from Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hWk).1, (Finset.mem_filter.mp hWk).2, hgood.1, hgood.2, hsepNot,
                    ⟨γ, (Finset.mem_filter.mp hγr.1).1, hWle⟩⟩, hWle⟩)
            · have hor : ¬ Invariant F W ∨ toGeneric Q_bad ∉ W := by tauto
              exact hγd.2 (show γ ∈ Γ_ni_q from Finset.mem_filter.mpr ⟨hγd.1, W,
                show W ∈ S_ni_q from Finset.mem_filter.mpr ⟨hWk, hor⟩, hWle⟩))
          (fun _ => F)
          (fun W hWm _ ⟨γ, hγ, hWle⟩ =>
            ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
              fun hsepW => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ))).2
                (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
              fun γ' hγ' _ => ⟨hon γ' (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ'))),
                (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ'))).2⟩⟩)
          (fun W hWm hWnot _ _ => by
            have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk => hWnot (Finset.mem_filter.mpr ⟨hWm, hk⟩)
            obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
            rw [hBout_box] at hQb; rw [hBout_sh] at hQord
            exact Or.inl ⟨rfl, Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ =>
              hQord γ (hsub (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ))))⟩)
        dsimp only [p_f] at hb
        rw [hc1_eq] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] at hb
        exact hb
      have hniq_card : Γ_ni_q.card ≤
          mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
          bvpTerm c0 c1 c2 c3p c4b 1 +
          (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
          cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1) := by
        have hb := bkk_4cut_gen_5D_bvp_cov (Γ := Γ_ni_q)
          (hm.mono ((Finset.filter_subset _ Γ_reg_bad).trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ Γ_F).trans hsub))))
          F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
          (fun γ hγ => hon γ (Finset.filter_subset _ Γ_F (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1)))
          Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
          true true false
          (fun γ hγ => hQ₁ord γ (Finset.filter_subset _ Γ_F (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
            (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1)).2)
          (fun _ => hprod_lt) (c1.1, c1.2.1, 0) ⟨by simp, hc1_ch⟩ rfl hc1_pos (lZ := 1) le_rfl
          (AllQ1 \ S_ni_q) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (by simp)
          (fun γ hγ => by
            obtain ⟨W, hWni, hWle⟩ := (Finset.mem_filter.mp hγ).2
            have hWAll := (Finset.mem_filter.mp (Finset.mem_filter.mp hWni).1).1
            exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWni, hWle⟩)
          (fun _ => F)
          (fun W hWm _ ⟨γ, hγ, hWle⟩ =>
            ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
              fun hsepW => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1)).2
                (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
              fun γ' hγ' _ => ⟨hon γ' (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.mem_filter.mp hγ').1)),
                (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.mem_filter.mp hγ').1)).2⟩⟩)
          (fun W hWm hWnot _ _ => by
            have hWni : W ∈ S_ni_q := by
              by_contra h; exact hWnot (Finset.mem_sdiff.mpr ⟨hWm, h⟩)
            rcases (Finset.mem_filter.mp hWni).2 with hni | hnq
            · exact Or.inr ⟨rfl, rfl, hni⟩
            · exact Or.inl ⟨rfl, Q_bad, hQbad_c1.1, hQbad_c1.2, hnq, fun γ hγ _ =>
                hQbad_ord γ (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
                  (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1)).2⟩)
        dsimp only [p_f] at hb
        rw [hc1_eq] at hb
        simp only [↓reduceIte, Bool.not_false, Bool.true_and, Nat.sub_self,
          max_eq_left (Nat.zero_le _), mul_one, decide_eq_true_eq] at hb
        exact hb
      have hsp : Γ_reg_bad.card = Γ_nk_out.card + Γ_ni_q.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
      rw [hsp]; exact (Nat.add_le_add hnk_card hniq_card).trans (le_of_eq (by
        simp only [Nat.add_assoc]))
  -- Peel continued marks `Γ_cont` on `S_good_Q₁`!
  let Γ_cont := Γ_reg_good.filter fun γ => ∃ W ∈ S_good_Q₁, W ≤ markIdeal (extend (s γ)) ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ W ∨
      ∃ C : K1_13_6_3.JetIdeal, toGeneric (K1_13_6.membershipTest F) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest F)).IsMinimalPrime C ∧ Invariant F C ∧ C ≤ markIdeal (extend (s γ)))
  let Γ_keep_reg := Γ_reg_good \ Γ_cont
  have hcont_card : Γ_cont.card ≤
      2 * (1 + 2 * 133672 * (bf - 1)) * (bf * deg_cont) + 2 * 133671 * (bf * deg_cont) +
      (if addDim2 then 2 * 133671 * (bf * c1.1 + bf * bf) else 0) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    have hcont_sub : Γ_cont ⊆ Γ := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
    have hW_min_cont : ∀ W ∈ S_good_Q₁, (intersectionIdeal F Q_cont).IsMinimalPrime W := fun W hW => by
      have hWf := Finset.mem_filter.mp hW
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
      have hht : W.height = 2 := K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
      exact isMinimalPrime_intersection_of_height_two hF hproper_cont hWm.isPrime hht
        (hWm.le (Ideal.subset_span (Or.inl rfl))) (hQcont_of W hWf.1 hWf.2.2.2.1)
    let Γ_cont_ng2 := Γ_cont \ GlobalDim2Cont Γ s BadPairs_reg
    have hng2_card : Γ_cont_ng2.card ≤
        2 * (1 + 2 * 133672 * (bf - 1)) * (bf * deg_cont) + 2 * 133671 * (bf * deg_cont) :=
      continued_marks_tw10b_sym3_76 hm (Finset.sdiff_subset.trans hcont_sub) BadPairs_reg hBad_reg_ok
        (fun γ hγ => (Finset.mem_sdiff.mp hγ).2)
        F Q_cont hF ht1 hproper_cont hFb hQcont_b
        (fun γ hγ => by
          have hγc := Finset.sdiff_subset hγ
          obtain ⟨W, hWg, hWle, hcase⟩ := (Finset.mem_filter.mp hγc).2
          have hWf := Finset.mem_filter.mp hWg
          exact ⟨W, hW_min_cont W hWg, hWf.2.2.2.2.1, hWf.2.2.1, hWle,
            (Finset.mem_filter.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hγc))).2,
            hBad_reg W hWf.1 hWf.2.1 hWf.2.2.1 hWf.2.2.2.1 hWf.2.2.2.2.1 hWf.2.2.2.2.2, hcase⟩)
    cases hdim : addDim2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have heq : Γ_cont_ng2 = Γ_cont := Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr fun γ hγ =>
        hnot_g2_reg hdim γ (Finset.filter_subset _ _ (Finset.filter_subset _ _ (Finset.filter_subset _ _ hγ))))
      rwa [heq] at hng2_card
    | true =>
      simp only [↓reduceIte]
      have hg2_card : (GlobalDim2Cont Γ s BadPairs_reg).card ≤ 2 * 133671 * (bf * c1.1 + bf * bf) := by
        have h1 := globalDim2Cont_card_le hm BadPairs_reg fun pq hpq => by
          obtain ⟨_, _, _, h1, _, h3, _, _, _, h7, _, _⟩ := hBad_reg_ok pq hpq
          exact ⟨h1, h3, h7⟩
        have h2 := (hBad_reg_dim2 hdim).trans ((Nat.mul_le_mul_right c1.1 hFb).trans (Nat.le_add_right _ (bf * bf)))
        have h3 : 2 * (133671 * ∑ pq ∈ BadPairs_reg, (shape pq.1).b * (shape pq.2).b) ≤
            2 * 133671 * (bf * c1.1 + bf * bf) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        exact h1.trans h3
      have hcov_c : Γ_cont ⊆ Γ_cont_ng2 ∪ GlobalDim2Cont Γ s BadPairs_reg := fun γ hγ => by
        by_cases hg : γ ∈ GlobalDim2Cont Γ s BadPairs_reg
        · exact Finset.mem_union_right _ hg
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hg⟩)
      exact ((Finset.card_le_card hcov_c).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hng2_card hg2_card)
  -- Build disjoint per-surface partition on `S_keep := S_keep_sep ∪ S_good_Q₁`!
  obtain ⟨Γ₂_sep, hdisj_sep, hcov_sep_eq, hspec_sep⟩ := partition_surfaces_disj S_keep_sep (fun γ hγ =>
    (Finset.mem_filter.mp (hks_sub hγ)).2)
  obtain ⟨Γ₂_reg, hdisj_reg, hcov_reg_eq, hspec_reg⟩ := partition_surfaces_disj S_good_Q₁ (fun γ hγ =>
    (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2)
  have hS_disj : Disjoint S_keep_sep S_good_Q₁ := by
    rw [Finset.disjoint_left]; intro W h1 h2
    have hWm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    exact (Finset.mem_filter.mp h2).2.2.2.2.1 (hWm.le (Ideal.subset_span (Or.inr rfl)))
  let S_keep := S_keep_sep ∪ S_good_Q₁
  let Γ_keep := Γ_keep_sep ∪ Γ_keep_reg
  let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_keep_sep then Γ₂_sep W else Γ₂_reg W
  have hΓ_disj : Disjoint Γ_keep_sep Γ_keep_reg := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    have hs1 := (Finset.mem_filter.mp (Finset.filter_subset _ _ (hks_sub h1))).2
    have hs2 := (Finset.mem_filter.mp (Finset.filter_subset _ _ (Finset.sdiff_subset h2))).2
    exact hs2 hs1
  refine ⟨Γ_keep, S_keep, Γ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (hks_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  · have h1 : S_keep_sep.card ≤ (shape F).b * (shape F).b := by
      have hc := minPrimes_card_le_mul_b hF ht1 hproper_sep
      have hsb : (shape (separant F)).b ≤ (shape F).b := by
        have h := Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))
        exact h.1.trans (Nat.sub_le _ _)
      exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
        (hc.trans (Nat.mul_le_mul_left _ hsb))
    have h2 : S_good_Q₁.card ≤ (shape F).b * c1.1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((minPrimes_card_le_mul_b hF ht1 hproper₁).trans (Nat.mul_le_mul_left _ hQ₁b))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  · have hcov_bad : Γ_F \ Γ_keep ⊆ Γ_sing_out ∪ Γ_sing_extra ∪ (Γ_sep_in \ Γ_keep_sep) ∪ Γ_reg_bad ∪ Γ_cont := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      by_cases hs : atJet (separant F) (extend (s γ)) = 0
      · have hγs : γ ∈ Γ_F_sep := Finset.mem_filter.mpr ⟨hd.1, hs⟩
        by_cases hi : γ ∈ Γ_sep_in
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hi, fun h => hd.2 (Finset.mem_union_left _ h)⟩)))
        · have hrem : γ ∈ Γ_sing_rem := Finset.mem_sdiff.mpr ⟨hγs, hi⟩
          by_cases he : γ ∈ Γ_sing_extra
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hrem, he⟩))))
      · have hγr : γ ∈ Γ_F_reg := Finset.mem_filter.mpr ⟨hd.1, hs⟩
        by_cases hg : γ ∈ Γ_reg_good
        · by_cases hc : γ ∈ Γ_cont
          · exact Finset.mem_union_right _ hc
          · exfalso; exact hd.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hg, hc⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγr, hg⟩))
    have hu1 := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    have hu2 := Finset.card_union_le (Γ_sing_out ∪ Γ_sing_extra ∪ (Γ_sep_in \ Γ_keep_sep)) Γ_reg_bad
    have hu3 := Finset.card_union_le (Γ_sing_out ∪ Γ_sing_extra) (Γ_sep_in \ Γ_keep_sep)
    have hu4 := Finset.card_union_le Γ_sing_out Γ_sing_extra
    have htot : (Γ_F \ Γ_keep).card ≤ Γ_sing_out.card + Γ_sing_extra.card + (Γ_sep_in \ Γ_keep_sep).card + Γ_reg_bad.card + Γ_cont.card := by omega
    unfold bvpGood2bCost; dsimp only
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsing_out_card hsing_extra_card) hks_card) hreg_bad_card) hcont_card
    refine htot.trans (hsum.trans (le_of_eq ?_))
    dsimp only [pb, bf, jf, c0, c2, c3p, c4b, c_out]; ring
  · intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂ W₁) (Γ₂ W₂)
    rcases Finset.mem_union.mp h1 with h1s | h1r <;> rcases Finset.mem_union.mp h2 with h2s | h2r
    · dsimp only [Γ₂]; rw [ite_eq_left h1s, ite_eq_left h2s]; exact hdisj_sep h1s h2s hne
    · dsimp only [Γ₂]; rw [ite_eq_left h1s, ite_eq_right (Finset.disjoint_right.mp hS_disj h2r)]
      exact hΓ_disj.mono (hspec_sep W₁ h1s).1 (hspec_reg W₂ h2r).1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hS_disj h1r), ite_eq_left h2s]
      exact hΓ_disj.symm.mono (hspec_reg W₁ h1r).1 (hspec_sep W₂ h2s).1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hS_disj h1r), ite_eq_right (Finset.disjoint_right.mp hS_disj h2r)]
      exact hdisj_reg h1r h2r hne
  · show Γ_keep_sep ∪ Γ_keep_reg = (S_keep_sep ∪ S_good_Q₁).biUnion Γ₂
    rw [Finset.union_biUnion]
    have hb1 : S_keep_sep.biUnion Γ₂ = S_keep_sep.biUnion Γ₂_sep :=
      Finset.biUnion_congr rfl fun W hW => ite_eq_left hW
    have hb2 : S_good_Q₁.biUnion Γ₂ = S_good_Q₁.biUnion Γ₂_reg :=
      Finset.biUnion_congr rfl fun W hW => ite_eq_right (Finset.disjoint_right.mp hS_disj hW)
    rw [hb1, hb2, ← hcov_sep_eq, ← hcov_reg_eq]
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWr
    · have hWf := Finset.mem_filter.mp hWs
      have hWr0 := Finset.mem_filter.mp hWf.1
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWr0.1
      have hht : W.height = 2 := K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hWm
      have hG2eq : Γ₂ W = Γ₂_sep W := ite_eq_left hWs
      refine ⟨hWm.isPrime, hht, hWr0.2.1, hWm.le (Ideal.subset_span (Or.inl rfl)),
        hG2eq ▸ (hspec_sep W hWs).1.trans Finset.subset_union_left,
        fun γ hγ => (hspec_sep W hWs).2 γ (hG2eq ▸ hγ), fun hcard2 =>
          hks_good W hWs (Γ₂ W) (hG2eq ▸ (hspec_sep W hWs).1) hcard2 (fun γ hγ => (hspec_sep W hWs).2 γ (hG2eq ▸ hγ))⟩
    · have hWf := Finset.mem_filter.mp hWr
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
      have hht : W.height = 2 := K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
      have hG2eq : Γ₂ W = Γ₂_reg W := ite_eq_right (Finset.disjoint_right.mp hS_disj hWr)
      refine ⟨hWm.isPrime, hht, hWf.2.1, hWm.le (Ideal.subset_span (Or.inl rfl)),
        hG2eq ▸ (hspec_reg W hWr).1.trans Finset.subset_union_right,
        fun γ hγ => (hspec_reg W hWr).2 γ (hG2eq ▸ hγ), fun hcard2 => ?_⟩
      have hsub_Γ : Γ₂ W ⊆ Γ :=
        (hG2eq ▸ (hspec_reg W hWr).1).trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub)))
      exact ⟨goodSurface2b_of_witness_le500 hm hWm.isPrime hht hsub_Γ (fun γ hγ => (hspec_reg W hWr).2 γ (hG2eq ▸ hγ))
        (desc_of_minPrime_pair hF ht1 hproper₁ ((Nat.mul_le_mul (hF_box.1.trans hb1_cap) (hQ₁b.trans hc1_bcap)).trans_lt (by decide)) hWm)
        ⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1.trans (by dsimp only; omega), hF_box.2.2.trans (by dsimp only; omega)⟩
        (hWm.le (Ideal.subset_span (Or.inl rfl))) hWf.2.2.2.2.1 hWf.2.2.1
        (fun hmt => by
          obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂ W).card)
          have hγ₀_d := Finset.mem_sdiff.mp ((hspec_reg W hWr).1 (hG2eq ▸ hγ₀))
          exact hγ₀_d.2 (Finset.mem_filter.mpr ⟨hγ₀_d.1, W, hWr, (hspec_reg W hWr).2 γ₀ (hG2eq ▸ hγ₀), Or.inl hmt⟩))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.filter_subset _ _ (Finset.sdiff_subset ((hspec_reg W hWr).1 (hG2eq ▸ hγ))))).2)
        (fun γ hγ C hCmin hCinv hCle => by
          have hγd := Finset.mem_sdiff.mp ((hspec_reg W hWr).1 (hG2eq ▸ hγ))
          have hmt : toGeneric (K1_13_6.membershipTest F) ∉ W := fun h =>
            hγd.2 (Finset.mem_filter.mpr ⟨hγd.1, W, hWr, (hspec_reg W hWr).2 γ (hG2eq ▸ hγ), Or.inl h⟩)
          exact hγd.2 (Finset.mem_filter.mpr ⟨hγd.1, W, hWr, (hspec_reg W hWr).2 γ (hG2eq ▸ hγ), Or.inr ⟨C, hmt, hCmin, hCinv, hCle⟩⟩))⟩

/-- Exact ENX `GoodSurface2b`-exporting factor engine matching `enxGood2bCost`! -/
theorem g230_enx_good2b_bound_76 {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    (hBout_box : B_out.box = ⟨32160, 13920, 4320⟩) (hBout_sh : B_out.shift = 1)
    {c1 : BJHCap} {l1 : ℕ}
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hc1_jcap : c1.2.1 ≤ 15000) (hl1 : 1 ≤ l1) (hl1_cap : l1 ≤ 400)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q₁ Q_PR : Row 4} (hF : Irreducible F) (hproper₁ : ¬ F ∣ Q₁) (hproper_pr : ¬ F ∣ Q_PR)
    (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    (hFsep_pair : (F, separant F) ∈ BadPairs)
    (hQPR_pair : (F, Q_PR) ∈ BadPairs)
    (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_c1 : (shape Q_PR).b ≤ c1.1 ∧ (shape Q_PR).j ≤ c1.2.1)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 120) (hj1_cap : j1 ≤ 45) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ enxGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2 ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hb1 : 1 ≤ b1 := (by omega : 1 ≤ (shape F).b).trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  let c_out : BJHCap := (32160, 13920, 0)
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133669
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
  let p_f : Shape := ⟨pb, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hF_pf : InBox (shape F) p_f := ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
  have hprod_lt : p_f.b * c1.1 < K1.p := by
    have h1 : p_f.b ≤ 120 := by dsimp [p_f, pb]; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) (by decide)
  -- Partition `Γ_F` into singular (`Γ_F_sep`) and regular (`Γ_F_reg`)!
  let Γ_F_sep := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_F_reg := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  -- PART A: Singular marks `Γ_F_sep` → `S_keep_sep`!
  let AllSep := (intersectionIdeal F (separant F)).minimalPrimesFinset
  let S_keep_sep := AllSep.filter fun W => IsGeoKeptSurface B_out W
  let S_sing_out := AllSep.filter fun W => ¬ IsGeoKeptSurface B_out W
  let Γ_sep_in := Γ_F_sep.filter fun γ => ∃ W ∈ S_keep_sep, W ≤ markIdeal (extend (s γ))
  let Γ_sing_out := Γ_F_sep \ Γ_sep_in
  have hsing_out_card : Γ_sing_out.card ≤ pureSingCost b1 j1 t1 c0 c_out 2 1 := by
    refine pure_sing_bound_77 hm (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans hsub))
      hF hF_box ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (Finset.filter_subset _ _ (Finset.sdiff_subset hγ)))
      (fun γ hγ => (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).2)
      ⟨by decide, by decide⟩ rfl (l_cut := 2) (multW := 1) (by decide) le_rfl
      S_sing_out (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγd := Finset.mem_sdiff.mp hγ
        have hγs := Finset.mem_filter.mp hγd.1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγs.1)
          · exact K1_13_6_1.mem_markIdeal.mpr hγs.2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hγd.2 (Finset.mem_filter.mpr ⟨hγd.1, W, Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩, hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        rw [hBout_box] at hQb; rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.filter_subset _ _ (Finset.sdiff_subset hγ)))⟩)
  obtain ⟨Γ_keep_sep, hks_sub, hks_card, hks_good⟩ :=
    sing_keep_good2b_bound_76 hm ((Finset.filter_subset _ Γ_F_sep).trans ((Finset.filter_subset _ Γ_F).trans hsub))
      hF hF_box ht1 hb1 hj3 ht1_ge h3t1 hb1_cap hj1_cap
      S_keep_sep (Finset.filter_subset _ AllSep)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      BadPairs hBad
      (fun γ hγ => hnot_g2 γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_sep hγ)))
      false Q_PR (fun h => by cases h) (fun h => by cases h)
      (fun W hW _ _ _ _ _ => ⟨(F, separant F), hFsep_pair,
        (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hW).1).le⟩)
  -- PART B: Regular marks `Γ_F_reg` → peel `Γ_ni_pr`, `Γ_cont_all`, `Γ_enx`, leaving `Γ_keep_reg` on `S_good_Q₁`!
  let AllQ1 := (intersectionIdeal F Q₁).minimalPrimesFinset
  let S_ni_pr := AllQ1.filter fun W => ¬ Invariant F W ∨ toGeneric Q_PR ∉ W
  let S_inv_pr := AllQ1.filter fun W => Invariant F W ∧ toGeneric Q_PR ∈ W ∧ toGeneric (separant F) ∉ W
  let S_good_Q₁ := S_inv_pr.filter fun W => IsGeoKeptSurface B_out W
  let S_nk_good := S_inv_pr.filter fun W => ¬ IsGeoKeptSurface B_out W
  let Γ_ni_pr := Γ_F_reg.filter fun γ => ∃ W ∈ S_ni_pr, W ≤ markIdeal (extend (s γ))
  let Γ_cont_all := Γ_F_reg.filter fun γ => ∃ W ∈ S_inv_pr, W ≤ markIdeal (extend (s γ)) ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ W ∨
      ∃ C : K1_13_6_3.JetIdeal, toGeneric (K1_13_6.membershipTest F) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest F)).IsMinimalPrime C ∧ Invariant F C ∧ C ≤ markIdeal (extend (s γ)))
  let Γ_reg_clean := Γ_F_reg \ (Γ_ni_pr ∪ Γ_cont_all)
  let Γ_keep_reg := Γ_reg_clean.filter fun γ => ∃ W ∈ S_good_Q₁, W ≤ markIdeal (extend (s γ))
  let Γ_enx := Γ_reg_clean \ Γ_keep_reg
  -- 1. `Γ_ni_pr` via `bkk_4cut_gen_5D_bvp_cov`!
  have hnipr_card : Γ_ni_pr.card ≤
      mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
      bvpTerm c0 c1 c2 c3p c4b 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1) := by
    have hb := bkk_4cut_gen_5D_bvp_cov (Γ := Γ_ni_pr)
      (hm.mono ((Finset.filter_subset _ Γ_F_reg).trans ((Finset.filter_subset _ Γ_F).trans hsub)))
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_reg hγ)))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
      true true false
      (fun γ hγ => hQ₁ord γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_reg hγ))
        (Finset.mem_filter.mp (Finset.filter_subset _ Γ_F_reg hγ)).2)
      (fun _ => hprod_lt) (c1.1, c1.2.1, 0) ⟨by simp, hc1_ch⟩ rfl hc1_pos (lZ := 1) le_rfl
      (AllQ1 \ S_ni_pr) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (by simp)
      (fun γ hγ => by
        obtain ⟨W, hWni, hWle⟩ := (Finset.mem_filter.mp hγ).2
        exact ⟨W, (Finset.mem_filter.mp hWni).1, fun h => (Finset.mem_sdiff.mp h).2 hWni, hWle⟩)
      (fun _ => F)
      (fun W hWm _ ⟨γ, hγ, hWle⟩ =>
        ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          fun hsepW => (Finset.mem_filter.mp (Finset.filter_subset _ Γ_F_reg hγ)).2
            (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
          fun γ' hγ' _ => ⟨hon γ' (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_reg hγ')),
            (Finset.mem_filter.mp (Finset.filter_subset _ Γ_F_reg hγ')).2⟩⟩)
      (fun W hWm hWnot _ _ => by
        have hWni : W ∈ S_ni_pr := by by_contra h; exact hWnot (Finset.mem_sdiff.mpr ⟨hWm, h⟩)
        rcases (Finset.mem_filter.mp hWni).2 with hni | hnq
        · exact Or.inr ⟨rfl, rfl, hni⟩
        · exact Or.inl ⟨rfl, Q_PR, hQPR_c1.1, hQPR_c1.2, hnq, fun γ hγ _ =>
            hQPR_ord γ (Finset.filter_subset _ Γ_F (Finset.filter_subset _ Γ_F_reg hγ))
              (Finset.mem_filter.mp (Finset.filter_subset _ Γ_F_reg hγ)).2⟩)
    dsimp only [p_f] at hb; rw [hc1_eq] at hb
    simp only [↓reduceIte, Bool.not_false, Bool.true_and, Nat.sub_self,
      max_eq_left (Nat.zero_le _), mul_one, decide_eq_true_eq] at hb
    exact hb
  -- 2. `Γ_cont_all` via `continued_marks_tw10b_77` with `(F, Q_PR)` (`b ≤ 4024`)!
  have hcont_card : Γ_cont_all.card ≤ 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 4024) + 2 * 133671 * (bf * 4024) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    exact continued_marks_tw10b_77 hm ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
      BadPairs hBad
      (fun γ hγ => hnot_g2 γ (Finset.filter_subset _ _ (Finset.filter_subset _ _ hγ)))
      F Q_PR hF ht1 hproper_pr hFb hQPR_box.1
      (fun γ hγ => by
        obtain ⟨W, hWi, hWle, hcase⟩ := (Finset.mem_filter.mp hγ).2
        have hWf := Finset.mem_filter.mp hWi
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        have hht : W.height = 2 := K1_13_6_1_2.pair_height
          (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
        have hmin_pr : (intersectionIdeal F Q_PR).IsMinimalPrime W :=
          isMinimalPrime_intersection_of_height_two hF hproper_pr hWm.isPrime hht
            (hWm.le (Ideal.subset_span (Or.inl rfl))) hWf.2.2.1
        exact ⟨W, hmin_pr, hWf.2.2.2, hWf.2.1, hWle,
          (Finset.mem_filter.mp (Finset.filter_subset _ _ hγ)).2,
          ⟨(F, Q_PR), hQPR_pair, hmin_pr.le⟩, hcase⟩)
  -- 3. `Γ_enx` via `bkk_4cut_gen_5D_enext_cov`!
  have henx_sub : Γ_enx ⊆ Γ :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans hsub))
  have hen_card : Γ_enx.card ≤
      mainSharedCostEnx c0 c1 c2 c_out c4E l1 2 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (2 - 1)) := by
    have hb := bkk_4cut_gen_5D_enext_cov (hm.mono henx_sub)
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ))))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩
      hc1_bcap hc1_jcap hl1 false
      (fun γ hγ => hQ₁ord γ (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ)))
        (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ))).2)
      c_out ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) (lZ := 2) (by decide)
      (by omega : 2 * max l1 2 ≤ 1000) (AllQ1 \ S_nk_good)
      (fun W hWm _ _ => by
        have hWmin := Ideal.mem_minimalPrimesFinset.mp hWm
        have hle1 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper₁).1 W hWmin).2.2
        have hle2 : (shape F).b * (shape Q₁).b < K1.p := (Nat.mul_le_mul hF_pf.1 hQ₁b).trans_lt hprod_lt
        exact K1_13_6_3_1_1.proof F Q₁ W hWmin (hle1.trans_lt (by exact_mod_cast hle2)))
      (by simp)
      (fun γ hγ => by
        have hγe := Finset.mem_sdiff.mp hγ
        have hγc := Finset.mem_sdiff.mp hγe.1
        have hγr := Finset.mem_filter.mp hγc.1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F Q₁ ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγr.1)
          · exact K1_13_6_1.mem_markIdeal.mpr (Koala6978.Jet4.Subcase2b5D.atJet_eq_zero_of_orderAt_5d
              (hQ₁ord γ hγr.1 hγr.2) hl1)
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWAll : W ∈ AllQ1 := Ideal.mem_minimalPrimesFinset.mpr hWm
        have hInv : Invariant F W := by
          by_contra hni; exact hγc.2 (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγc.1, W, Finset.mem_filter.mpr ⟨hWAll, Or.inl hni⟩, hWle⟩))
        have hPR : toGeneric Q_PR ∈ W := by
          by_contra hnq; exact hγc.2 (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγc.1, W, Finset.mem_filter.mpr ⟨hWAll, Or.inr hnq⟩, hWle⟩))
        have hsepW : toGeneric (separant F) ∉ W := fun h => hγr.2 (K1_13_6_1.mem_markIdeal.mp (hWle h))
        have hWinv : W ∈ S_inv_pr := Finset.mem_filter.mpr ⟨hWAll, hInv, hPR, hsepW⟩
        have hnotk : ¬ IsGeoKeptSurface B_out W := fun hk =>
          hγe.2 (Finset.mem_filter.mpr ⟨hγe.1, W, Finset.mem_filter.mpr ⟨hWinv, hk⟩, hWle⟩)
        have hWnk : W ∈ S_nk_good := Finset.mem_filter.mpr ⟨hWinv, hnotk⟩
        exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWnk, hWle⟩)
      (fun _ => F)
      (fun W hWm hnot ⟨γ₀, hγ₀, hWle₀⟩ => by
        have hWnk : W ∈ S_nk_good := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, h⟩)
        have hWinv := (Finset.mem_filter.mp hWnk).1
        have hWsp := (Finset.mem_filter.mp hWinv).2
        have hγ₀c := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ₀).1
        have hmem_not : toGeneric (K1_13_6.membershipTest F) ∉ W := fun hmt =>
          hγ₀c.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ₀c.1, W, hWinv, hWle₀, Or.inl hmt⟩))
        refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          hWsp.2.2, hWsp.1, hmem_not,
          fun γ hγ _ => ⟨hon γ (Finset.filter_subset _ _ (Finset.sdiff_subset (Finset.sdiff_subset hγ))),
            (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset hγ))).2⟩,
          fun C4 hC4m hC4inv γ hγ hC4le =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).2 (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1, W, hWinv,
                (le_sup_left.trans hC4m.le).trans hC4le, Or.inr ⟨C4, hmem_not, hC4m, hC4inv, hC4le⟩⟩))⟩)
      (fun W hWm hnot _ _ => by
        have hWnk : W ∈ S_nk_good := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, h⟩)
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out (Finset.mem_filter.mp hWnk).2
        rw [hBout_box] at hQb; rw [hBout_sh] at hQord
        exact ⟨Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (henx_sub hγ)⟩)
    dsimp only [p_f] at hb; rw [hc1_eq] at hb
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_eq_true_eq] using hb
  -- Combine `S_keep := S_keep_sep ∪ S_good_Q₁`!
  obtain ⟨Γ₂_sep, hdisj_sep, hcov_sep_eq, hspec_sep⟩ := partition_surfaces_disj S_keep_sep (fun γ hγ =>
    (Finset.mem_filter.mp (hks_sub hγ)).2)
  obtain ⟨Γ₂_reg, hdisj_reg, hcov_reg_eq, hspec_reg⟩ := partition_surfaces_disj S_good_Q₁ (fun γ hγ =>
    (Finset.mem_filter.mp hγ).2)
  have hS_disj : Disjoint S_keep_sep S_good_Q₁ := by
    rw [Finset.disjoint_left]; intro W h1 h2
    have hWm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h1).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2 (hWm.le (Ideal.subset_span (Or.inr rfl)))
  let S_keep := S_keep_sep ∪ S_good_Q₁
  let Γ_keep := Γ_keep_sep ∪ Γ_keep_reg
  let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_keep_sep then Γ₂_sep W else Γ₂_reg W
  have hΓ_disj : Disjoint Γ_keep_sep Γ_keep_reg := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    have hs1 := (Finset.mem_filter.mp (Finset.filter_subset _ _ (hks_sub h1))).2
    have hs2 := (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.filter_subset _ _ h2))).2
    exact hs2 hs1
  refine ⟨Γ_keep, S_keep, Γ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (hks_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
  · have h1 : S_keep_sep.card ≤ (shape F).b * (shape F).b := by
      have hc := minPrimes_card_le_mul_b hF ht1 hproper_sep
      have hsb : (shape (separant F)).b ≤ (shape F).b :=
        (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1.trans (Nat.sub_le _ _)
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hc.trans (Nat.mul_le_mul_left _ hsb))
    have h2 : S_good_Q₁.card ≤ (shape F).b * c1.1 :=
      (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
        ((minPrimes_card_le_mul_b hF ht1 hproper₁).trans (Nat.mul_le_mul_left _ hQ₁b))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  · have hcov_bad : Γ_F \ Γ_keep ⊆ Γ_sing_out ∪ (Γ_sep_in \ Γ_keep_sep) ∪ Γ_ni_pr ∪ Γ_cont_all ∪ Γ_enx := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      by_cases hs : atJet (separant F) (extend (s γ)) = 0
      · have hγs : γ ∈ Γ_F_sep := Finset.mem_filter.mpr ⟨hd.1, hs⟩
        by_cases hi : γ ∈ Γ_sep_in
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hi, fun h => hd.2 (Finset.mem_union_left _ h)⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hγs, hi⟩))))
      · have hγr : γ ∈ Γ_F_reg := Finset.mem_filter.mpr ⟨hd.1, hs⟩
        by_cases hni : γ ∈ Γ_ni_pr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hni))
        · by_cases hc : γ ∈ Γ_cont_all
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
          · have hcl : γ ∈ Γ_reg_clean := Finset.mem_sdiff.mpr ⟨hγr, fun h => by
              rcases Finset.mem_union.mp h with h1 | h2; exact hni h1; exact hc h2⟩
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcl, fun h => hd.2 (Finset.mem_union_right _ h)⟩)
    have hu1 := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    have hu2 := Finset.card_union_le (Γ_sing_out ∪ (Γ_sep_in \ Γ_keep_sep) ∪ Γ_ni_pr) Γ_cont_all
    have hu3 := Finset.card_union_le (Γ_sing_out ∪ (Γ_sep_in \ Γ_keep_sep)) Γ_ni_pr
    have hu4 := Finset.card_union_le Γ_sing_out (Γ_sep_in \ Γ_keep_sep)
    have htot : (Γ_F \ Γ_keep).card ≤ Γ_sing_out.card + (Γ_sep_in \ Γ_keep_sep).card + Γ_ni_pr.card + Γ_cont_all.card + Γ_enx.card := by omega
    unfold enxGood2bCost; dsimp only
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsing_out_card hks_card) hnipr_card) hcont_card) hen_card
    refine htot.trans (hsum.trans (le_of_eq ?_))
    dsimp only [pb, bf, jf, c0, c2, c3p, c4b, c4E, c_out]; ring
  · intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂ W₁) (Γ₂ W₂)
    rcases Finset.mem_union.mp h1 with h1s | h1r <;> rcases Finset.mem_union.mp h2 with h2s | h2r
    · dsimp only [Γ₂]; rw [ite_eq_left h1s, ite_eq_left h2s]; exact hdisj_sep h1s h2s hne
    · dsimp only [Γ₂]; rw [ite_eq_left h1s, ite_eq_right (Finset.disjoint_right.mp hS_disj h2r)]
      exact hΓ_disj.mono (hspec_sep W₁ h1s).1 (hspec_reg W₂ h2r).1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hS_disj h1r), ite_eq_left h2s]
      exact hΓ_disj.symm.mono (hspec_reg W₁ h1r).1 (hspec_sep W₂ h2s).1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hS_disj h1r), ite_eq_right (Finset.disjoint_right.mp hS_disj h2r)]
      exact hdisj_reg h1r h2r hne
  · show Γ_keep_sep ∪ Γ_keep_reg = (S_keep_sep ∪ S_good_Q₁).biUnion Γ₂
    rw [Finset.union_biUnion]
    have hb1 : S_keep_sep.biUnion Γ₂ = S_keep_sep.biUnion Γ₂_sep :=
      Finset.biUnion_congr rfl fun W hW => ite_eq_left hW
    have hb2 : S_good_Q₁.biUnion Γ₂ = S_good_Q₁.biUnion Γ₂_reg :=
      Finset.biUnion_congr rfl fun W hW => ite_eq_right (Finset.disjoint_right.mp hS_disj hW)
    rw [hb1, hb2, ← hcov_sep_eq, ← hcov_reg_eq]
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWr
    · have hWf := Finset.mem_filter.mp hWs
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
      have hht : W.height = 2 := K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hWm
      have hG2eq : Γ₂ W = Γ₂_sep W := ite_eq_left hWs
      refine ⟨hWm.isPrime, hht, hWf.2, hWm.le (Ideal.subset_span (Or.inl rfl)),
        hG2eq ▸ (hspec_sep W hWs).1.trans Finset.subset_union_left,
        fun γ hγ => (hspec_sep W hWs).2 γ (hG2eq ▸ hγ), fun hcard2 =>
          hks_good W hWs (Γ₂ W) (hG2eq ▸ (hspec_sep W hWs).1) hcard2 (fun γ hγ => (hspec_sep W hWs).2 γ (hG2eq ▸ hγ))⟩
    · have hWf := Finset.mem_filter.mp hWr
      have hWi := Finset.mem_filter.mp hWf.1
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWi.1
      have hht : W.height = 2 := K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
      have hG2eq : Γ₂ W = Γ₂_reg W := ite_eq_right (Finset.disjoint_right.mp hS_disj hWr)
      refine ⟨hWm.isPrime, hht, hWf.2, hWm.le (Ideal.subset_span (Or.inl rfl)),
        hG2eq ▸ (hspec_reg W hWr).1.trans Finset.subset_union_right,
        fun γ hγ => (hspec_reg W hWr).2 γ (hG2eq ▸ hγ), fun hcard2 => ?_⟩
      have hsub_Γ : Γ₂ W ⊆ Γ :=
        (hG2eq ▸ (hspec_reg W hWr).1).trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans ((Finset.filter_subset _ _).trans hsub)))
      exact ⟨goodSurface2b_of_witness_le500 hm hWm.isPrime hht hsub_Γ (fun γ hγ => (hspec_reg W hWr).2 γ (hG2eq ▸ hγ))
        (desc_of_minPrime_pair hF ht1 hproper₁ ((Nat.mul_le_mul (hF_box.1.trans hb1_cap) (hQ₁b.trans hc1_bcap)).trans_lt (by decide)) hWm)
        ⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1.trans (by dsimp only; omega), hF_box.2.2.trans (by dsimp only; omega)⟩
        (hWm.le (Ideal.subset_span (Or.inl rfl))) hWi.2.2.2 hWi.2.1
        (fun hmt => by
          obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂ W).card)
          have hγ₀_cl := Finset.mem_sdiff.mp (Finset.filter_subset _ _ ((hspec_reg W hWr).1 (hG2eq ▸ hγ₀)))
          exact hγ₀_cl.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ₀_cl.1, W, hWf.1, (hspec_reg W hWr).2 γ₀ (hG2eq ▸ hγ₀), Or.inl hmt⟩)))
        (fun γ hγ => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.filter_subset _ _ ((hspec_reg W hWr).1 (hG2eq ▸ hγ))))).2)
        (fun γ hγ C hCmin hCinv hCle => by
          have hγ_cl := Finset.mem_sdiff.mp (Finset.filter_subset _ _ ((hspec_reg W hWr).1 (hG2eq ▸ hγ)))
          have hmt : toGeneric (K1_13_6.membershipTest F) ∉ W := fun h =>
            hγ_cl.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ_cl.1, W, hWf.1, (hspec_reg W hWr).2 γ (hG2eq ▸ hγ), Or.inl h⟩))
          exact hγ_cl.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ_cl.1, W, hWf.1, (hspec_reg W hWr).2 γ (hG2eq ▸ hγ),
            Or.inr ⟨C, hmt, hCmin, hCinv, hCle⟩⟩)))⟩

/-! ### Section 3: The 6 `GoodSurface2b`-Exporting Factor Dispatchers -/

/-- 1. `PR0_fast` (`IsKeptFactor B_PR0 ∧ ¬ IsKeptFactor B_24K200`): `≤ 560 B * W17` + `GoodSurface2b`!
    100% self-contained via `exists_basis_cut_of_not_kept_tw` + `mem_pow3_of_pow_mul_mem_U_of_kept` (ZERO `Q_230` needed!). -/
theorem g230_dispatch_pr0_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K200 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h200_box : B_24K200.box = ⟨32160, 13920, 4320⟩) (h200_sh : B_24K200.shift = 200)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h200_same_U : ∀ r, B_24K1.U r = B_24K200.U r) (h200_same_max : B_24K1.maxOrder = B_24K200.maxOrder)
    (rg200 : ∀ r ∈ Finset.Icc 1 B_24K200.maxOrder, Fin (B_24K200.d r) → Row 4)
    (hspan200 : ∀ r (hr : r ∈ Finset.Icc 1 B_24K200.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg200 r hr i))) = B_24K200.U r)
    (hrg200_props : ∀ r (hr : r ∈ Finset.Icc 1 B_24K200.maxOrder) (i : Fin (B_24K200.d r)),
      rg200 r hr i ≠ 0 ∧ InBox (shape (rg200 r hr i)) B_24K200.box ∧
      K1_13.TrueWeightLE (rg200 r hr i) 5000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg200 r hr i) (extend (s γ)) r)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hF_tw : K1_13.TrueWeightLE F 2000000000) (hFsep_bp : (F, separant F) ∈ BadPairs)
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot200 : ¬ IsKeptFactor B_24K200 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ 560000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  have hc1 := List.all_eq_true.mp pr0Good2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp pr0Good2bTiles_ok T hTm
  unfold checkPr0Good2bTile at hTok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hTok
  obtain ⟨r, k, Q₁, hr, hk_lt, hQ₁0, hprop₁, hQ₁box, hQ₁tw, hQ₁ord, hQ₁U⟩ :=
    exists_basis_cut_of_not_kept_tw B_24K200 rg200 hspan200 hrg200_props hF ht1 hF_gen hnot200
  rw [h200_box] at hQ₁box; rw [h200_sh] at hr hk_lt hQ₁ord
  have hK1p : 2000000000 < K1.p := by decide
  have hrel₁ := isRelPrime_toGeneric_core hF hprop₁
  obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
    g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
      (c1 := (32160, 13920, 0)) (l1 := 201) (deg_cont := 32160) (extraSingCost := 0)
      (addQ230Hi := false) (addDim2 := true) (keepSepPred := fun _ => True)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hF hprop₁ hprop₁ hQ₁box.1 hQ₁box.2.1 (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
      hQ₁box.1 (fun W hW _ => (Ideal.mem_minimalPrimesFinset.mp hW).le (Ideal.subset_span (Or.inr rfl)))
      ⟨hQ₁box.1, hQ₁box.2.1⟩
      (fun γ hγ hs m hm => (Nat.succ_le_succ (Nat.zero_le _)).trans (hQ₁ord γ (hsub hγ) hs m hm))
      (fun h => by cases h) (fun h => by cases h)
      BadPairs hBad hnot_g2
      (fun W hW _ _ _ _ _ _ _ _ => ⟨(F, separant F), hFsep_bp, (Ideal.mem_minimalPrimesFinset.mp hW).le⟩)
      (fun Γ_x _ _ hx => by
        have hemp : Γ_x = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
          obtain ⟨_, _, _, hnt, _⟩ := hx γ hγ; exact hnt trivial
        rw [hemp, Finset.card_empty])
      {(F, Q₁)}
      (fun pq hpq => by
        rcases Finset.mem_singleton.mp hpq with rfl
        exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hF,
          ⟨le_rfl, le_max_left _ _, le_rfl⟩, ht1, by omega, by omega, by omega, hprop₁, hF_tw, hQ₁tw⟩)
      (fun h => by cases h)
      (fun _ => by simp only [Finset.sum_singleton]; exact Nat.mul_le_mul_left _ hQ₁box.1)
      (fun W hW hgeo _ _ hsepW _ => by
        have hWm := Ideal.mem_minimalPrimesFinset.mp hW
        have hht : W.height = 2 := K1_13_6_1_2.pair_height
          (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
        have hkept1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
          (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
        have hr1 : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
          rw [h1_sh, h200_same_max]; simp only [Finset.mem_Icc] at hr ⊢; omega
        have hk6 : k + 6 ≤ r - B_24K1.shift := by rw [h1_sh]; simp only [Finset.mem_Icc] at hr; omega
        exact ⟨(F, Q₁), Finset.mem_singleton_self _, hWm.le,
          Or.inr (mem_pow3_of_pow_mul_mem_U_of_kept hWm.isPrime hht hkept1 hF.ne_zero hQ₁0 hsepW hr1 hk6
            (by rw [h200_same_U]; exact hQ₁U))⟩)
      ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (hTok.1.1.trans (by decide)) (hTok.1.2.1.trans (by decide)) hTok.1.2.2.1 hTok.1.2.2.2 hon
  rw [Nat.add_zero] at hcard
  exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard.trans (hTok.2.trans (Nat.mul_le_mul_left _ (by omega))), hdisj, hcov, hSspec⟩

/-- 2. `K_200` (`IsKeptFactor B_PR0 ∧ ¬ IsKeptFactor B_24K60`): `≤ 1,430 B * W17` + `GoodSurface2b`!
    100% self-contained via `exists_basis_cut_of_not_kept_tw` + `mem_pow3_of_pow_mul_mem_U_of_kept` (ZERO `Q_230` needed!). -/
theorem g230_dispatch_k200_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K60 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h60_same_U : ∀ r, B_24K1.U r = B_24K60.U r) (h60_same_max : B_24K1.maxOrder = B_24K60.maxOrder)
    (rg60 : ∀ r ∈ Finset.Icc 1 B_24K60.maxOrder, Fin (B_24K60.d r) → Row 4)
    (hspan60 : ∀ r (hr : r ∈ Finset.Icc 1 B_24K60.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg60 r hr i))) = B_24K60.U r)
    (hrg60_props : ∀ r (hr : r ∈ Finset.Icc 1 B_24K60.maxOrder) (i : Fin (B_24K60.d r)),
      rg60 r hr i ≠ 0 ∧ InBox (shape (rg60 r hr i)) B_24K60.box ∧
      K1_13.TrueWeightLE (rg60 r hr i) 5000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg60 r hr i) (extend (s γ)) r)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hF_tw : K1_13.TrueWeightLE F 2000000000) (hFsep_bp : (F, separant F) ∈ BadPairs)
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ 1430000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  have hc1 := List.all_eq_true.mp k200Good2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp k200Good2bTiles_ok T hTm
  unfold checkK200Good2bTile at hTok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hTok
  obtain ⟨r, k, Q₁, hr, hk_lt, hQ₁0, hprop₁, hQ₁box, hQ₁tw, hQ₁ord, hQ₁U⟩ :=
    exists_basis_cut_of_not_kept_tw B_24K60 rg60 hspan60 hrg60_props hF ht1 hF_gen hnot60
  rw [h60_box] at hQ₁box; rw [h60_sh] at hr hk_lt hQ₁ord
  have hK1p : 2000000000 < K1.p := by decide
  have hrel₁ := isRelPrime_toGeneric_core hF hprop₁
  obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
    g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
      (c1 := (32160, 13920, 0)) (l1 := 61) (deg_cont := 32160) (extraSingCost := 0)
      (addQ230Hi := false) (addDim2 := true) (keepSepPred := fun _ => True)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hF hprop₁ hprop₁ hQ₁box.1 hQ₁box.2.1 (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
      hQ₁box.1 (fun W hW _ => (Ideal.mem_minimalPrimesFinset.mp hW).le (Ideal.subset_span (Or.inr rfl)))
      ⟨hQ₁box.1, hQ₁box.2.1⟩
      (fun γ hγ hs m hm => (Nat.succ_le_succ (Nat.zero_le _)).trans (hQ₁ord γ (hsub hγ) hs m hm))
      (fun h => by cases h) (fun h => by cases h)
      BadPairs hBad hnot_g2
      (fun W hW _ _ _ _ _ _ _ _ => ⟨(F, separant F), hFsep_bp, (Ideal.mem_minimalPrimesFinset.mp hW).le⟩)
      (fun Γ_x _ _ hx => by
        have hemp : Γ_x = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
          obtain ⟨_, _, _, hnt, _⟩ := hx γ hγ; exact hnt trivial
        rw [hemp, Finset.card_empty])
      {(F, Q₁)}
      (fun pq hpq => by
        rcases Finset.mem_singleton.mp hpq with rfl
        exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hF,
          ⟨le_rfl, le_max_left _ _, le_rfl⟩, ht1, by omega, by omega, by omega, hprop₁, hF_tw, hQ₁tw⟩)
      (fun h => by cases h)
      (fun _ => by simp only [Finset.sum_singleton]; exact Nat.mul_le_mul_left _ hQ₁box.1)
      (fun W hW hgeo _ _ hsepW _ => by
        have hWm := Ideal.mem_minimalPrimesFinset.mp hW
        have hht : W.height = 2 := K1_13_6_1_2.pair_height
          (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
        have hkept1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
          (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
        have hr1 : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
          rw [h1_sh, h60_same_max]; simp only [Finset.mem_Icc] at hr ⊢; omega
        have hk6 : k + 6 ≤ r - B_24K1.shift := by rw [h1_sh]; simp only [Finset.mem_Icc] at hr; omega
        exact ⟨(F, Q₁), Finset.mem_singleton_self _, hWm.le,
          Or.inr (mem_pow3_of_pow_mul_mem_U_of_kept hWm.isPrime hht hkept1 hF.ne_zero hQ₁0 hsepW hr1 hk6
            (by rw [h60_same_U]; exact hQ₁U))⟩)
      ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (hTok.1.1.trans (by decide)) (hTok.1.2.1.trans (by decide)) hTok.1.2.2.1 hTok.1.2.2.2 hon
  rw [Nat.add_zero] at hcard
  exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard.trans (hTok.2.trans (Nat.mul_le_mul_left _ (by omega))), hdisj, hcov, hSspec⟩

/-- 3. `m0` in `R3` (`isPers24BShape2b`, `¬ F ∣ Q_230`, `¬ IsKeptFactor B_24K60`):
    - `¬ IsKeptFactor B_8K30`: `≤ 1,180 B * W17`,
    - `IsKeptFactor B_8K30`: `≤ 1,470 B * W17` (`+290 B` surcharge inside `W(P8k30 \ G230)`!). -/
theorem m0_dispatch_R3_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 B_24K60 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (BadPairs_sep : Finset (Row 4 × Row 4))
    (hBad_sep : ∀ pq ∈ BadPairs_sep, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2_sep : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs_sep)
    (BadPairs_reg : Finset (Row 4 × Row 4))
    (hBad_reg : ∀ pq ∈ BadPairs_reg, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2_reg : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs_reg)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQ230_reg : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_230 (extend (s γ)) 1)
    (hQ230_sep : (∀ γ ∈ Γ_F, atJet Q_230 (extend (s γ)) = 0) ∨ (F, separant F) ∈ BadPairs_sep)
    (hBad_Q230_sep : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → IsKeptSurface B_PR0 W →
      toGeneric F ∈ W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_sep, intersectionIdeal pq.1 pq.2 ≤ W)
    (hBad_Q230_reg : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_24K1 W →
      toGeneric F ∈ W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_reg, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))
    (ht1 : 1 ≤ (shape F).t) (hF_pers : (shape F).j ≤ 10 ∧ (shape F).t ≤ 3 ∧
      (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j)
    (hndvd_Q230 : ¬ F ∣ Q_230) (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤
        (if IsKeptFactor B_8K30 (toGen F) then 1470000000000 else 1180000000000) *
          ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hc1 := List.all_eq_true.mp m0Good2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp m0Good2bTiles_ok T hTm
  unfold checkM0Good2bTile at hTok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hTok
  have hK1p : 2000000000 < K1.p := by decide
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (by omega)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hFb_box : InBox (shape F) ⟨T.b1, T.j1, T.t1⟩ := ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩
  have hTb1_ge : 1 ≤ T.b1 := (by omega : 1 ≤ (shape F).b).trans hTb.2.1
  have hTj1_ge : 3 ≤ T.j1 := (by omega : 3 ≤ (shape F).j).trans hTb.2.2.2.1
  have hTj1_lt : T.j1 < K1.p := by have := hTok.1.1.2.1; omega
  have hBad_sep_in : ∀ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      IsGeoKeptSurface B_24K1 W → (IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_PR0 W) →
      (true = true → toGeneric Q_230 ∈ W) →
      (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_sep, intersectionIdeal pq.1 pq.2 ≤ W := fun W hW _ h30pr hq hhit g hg hsep hinv => by
    have hWm := Ideal.mem_minimalPrimesFinset.mp hW
    have hht : W.height = 2 := K1_13_6_1_2.pair_height
      (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hWm
    have h30k : IsKeptSurface B_8K30 W := isKeptSurface_of_geoKept_univ B_8K30
      (by rw [h30_box]; decide) (by rw [h30_sh, h30_sym, h30_need]; decide) hWm.isPrime hht h30pr.1
    have hPRk : IsKeptSurface B_PR0 W := isKeptSurface_of_geoKept_univ B_PR0
      (by rw [hPR_box]; decide) (by rw [hPR_sh, hPR_sym, hPR_need]; decide) hWm.isPrime hht h30pr.2
    exact hBad_Q230_sep W hWm.isPrime hht h30k hPRk (hWm.le (Ideal.subset_span (Or.inl rfl))) (hq rfl) hhit g hg hsep hinv
  have hExtra_m0 : ∀ Γ_x : Finset K, Γ_x ⊆ Γ_F →
      (∀ γ ∈ Γ_x, atJet (separant F) (extend (s γ)) = 0) →
      (∀ γ ∈ Γ_x, ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
        IsGeoKeptSurface B_24K1 W ∧ ¬ (IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_PR0 W) ∧ W ≤ markIdeal (extend (s γ))) →
      Γ_x.card ≤ m0SepExtra T.b1 T.j1 T.t1 := by
    intro Γ_x hx_sub hx_sep hx_cov
    let S30 := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_8K30 W
    let SPR := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_PR0 W
    let Γ_30 := Γ_x.filter fun γ => ∃ W ∈ S30, W ≤ markIdeal (extend (s γ))
    let Γ_PR := Γ_x \ Γ_30
    have h30_c : Γ_30.card ≤ pureSingCost T.b1 T.j1 T.t1 (max (max T.b1 T.j1) (max (T.j1 + 1) 5), max T.j1 4, 0) (10667, 4667, 0) 31 1 :=
      pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hx_sub.trans hsub))
        hF hFb_box ht1 hTj1_lt hTb1_ge hTj1_ge hTok.1.1.2.2.1 hTok.1.1.2.2.2
        (fun γ hγ => hon γ (hx_sub (Finset.filter_subset _ _ hγ)))
        (fun γ hγ => hx_sep γ (Finset.filter_subset _ _ hγ))
        ⟨by decide, by decide⟩ rfl (l_cut := 31) (multW := 1) (by decide) le_rfl
        S30 (Finset.filter_subset _ _)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
          obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K30 hWf.2
          rw [h30_box] at hQb; rw [h30_sh] at hQord
          exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
            Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (hx_sub (Finset.filter_subset _ _ hγ)))⟩)
    have hPR_c : Γ_PR.card ≤ pureSingCost T.b1 T.j1 T.t1 (max (max T.b1 T.j1) (max (T.j1 + 1) 5), max T.j1 4, 0) (4024, 1679, 0) 1 1 :=
      pure_sing_bound_77 hm (Finset.sdiff_subset.trans (hx_sub.trans hsub))
        hF hFb_box ht1 hTj1_lt hTb1_ge hTj1_ge hTok.1.1.2.2.1 hTok.1.1.2.2.2
        (fun γ hγ => hon γ (hx_sub (Finset.sdiff_subset hγ)))
        (fun γ hγ => hx_sep γ (Finset.sdiff_subset hγ))
        ⟨by decide, by decide⟩ rfl (l_cut := 1) (multW := 1) le_rfl le_rfl
        SPR (Finset.filter_subset _ _)
        (fun γ hγ => by
          have hd := Finset.mem_sdiff.mp hγ
          obtain ⟨W, hWm, _, hnot, hWle⟩ := hx_cov γ hd.1
          have h30 : IsGeoKeptSurface B_8K30 W := by
            by_contra h3; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, W, Finset.mem_filter.mpr ⟨hWm, h3⟩, hWle⟩)
          have hnPR : ¬ IsGeoKeptSurface B_PR0 W := fun hpr => hnot ⟨h30, hpr⟩
          exact ⟨W, Finset.mem_filter.mpr ⟨hWm, hnPR⟩, hWle⟩)
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
          obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_PR0 hWf.2
          rw [hPR_box] at hQb; rw [hPR_sh] at hQord
          exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
            Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (hx_sub (Finset.sdiff_subset hγ)))⟩)
    have hsp : Γ_x.card = Γ_30.card + Γ_PR.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    unfold m0SepExtra; dsimp only; omega
  have hcost_mono : ∀ (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ),
      bvpGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2 308 false false ≤
      bvpGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2 308 true false := fun b1 j1 t1 c1 l1 => by
    unfold bvpGood2bCost singKeepGood2bCost; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) _
  by_cases hk30 : IsKeptFactor B_8K30 (toGen F)
  · rw [ite_eq_left hk30]
    obtain ⟨Q₁, hprop₁, hQ₁b, hQ₁j, hQ₁ord⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
    rw [h60_box] at hQ₁b hQ₁j; dsimp only at hQ₁b hQ₁j; rw [h60_sh] at hQ₁ord
    have hrel₁ := isRelPrime_toGeneric_core hF hprop₁
    rcases hQ230_sep with hQ230_on | hsep_bp
    · obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
        g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
          (c1 := (32160, 13920, 0)) (l1 := 61) (deg_cont := 308) (extraSingCost := m0SepExtra T.b1 T.j1 T.t1)
          (addQ230Hi := true) (addDim2 := false) (keepSepPred := fun W => IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_PR0 W)
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
          hF hprop₁ hndvd_Q230 hQ₁b hQ₁j (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
          hQ230_box.1 (fun _ _ h => h) ⟨hQ230_box.1.trans (by decide), hQ230_box.2.1.trans (by decide)⟩
          hQ230_reg (fun _ => hQ230_box) (fun _ => hQ230_on)
          BadPairs_sep hBad_sep hnot_g2_sep hBad_sep_in hExtra_m0
          BadPairs_reg hBad_reg (fun _ => hnot_g2_reg) (fun h => by cases h)
          (fun W hW hgeo hinv hq hsepW hhit => by
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hht : W.height = 2 := K1_13_6_1_2.pair_height
              (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
            have hk1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
              (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
            exact hBad_Q230_reg W hWm.isPrime hht hk1 (hWm.le (Ideal.subset_span (Or.inl rfl))) hq hhit F
              (hWm.le (Ideal.subset_span (Or.inl rfl))) hsepW hinv)
          hFb_box ht1 (hTok.1.1.1.trans (by decide)) (hTok.1.1.2.1.trans (by decide)) hTok.1.1.2.2.1 hTok.1.1.2.2.2 hon
      exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard.trans (hTok.2.trans (Nat.mul_le_mul_left _ (by omega))), hdisj, hcov, hSspec⟩
    · obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
        g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
          (c1 := (32160, 13920, 0)) (l1 := 61) (deg_cont := 308) (extraSingCost := 0)
          (addQ230Hi := false) (addDim2 := false) (keepSepPred := fun _ => True)
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
          hF hprop₁ hndvd_Q230 hQ₁b hQ₁j (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
          hQ230_box.1 (fun _ _ h => h) ⟨hQ230_box.1.trans (by decide), hQ230_box.2.1.trans (by decide)⟩
          hQ230_reg (fun h => by cases h) (fun h => by cases h)
          BadPairs_sep hBad_sep hnot_g2_sep
          (fun W hW _ _ _ _ _ _ _ _ => ⟨(F, separant F), hsep_bp, (Ideal.mem_minimalPrimesFinset.mp hW).le⟩)
          (fun Γ_x _ _ hx => by
            have hemp : Γ_x = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
              obtain ⟨_, _, _, hnt, _⟩ := hx γ hγ; exact hnt trivial
            rw [hemp, Finset.card_empty])
          BadPairs_reg hBad_reg (fun _ => hnot_g2_reg) (fun h => by cases h)
          (fun W hW hgeo hinv hq hsepW hhit => by
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hht : W.height = 2 := K1_13_6_1_2.pair_height
              (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
            have hk1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
              (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
            exact hBad_Q230_reg W hWm.isPrime hht hk1 (hWm.le (Ideal.subset_span (Or.inl rfl))) hq hhit F
              (hWm.le (Ideal.subset_span (Or.inl rfl))) hsepW hinv)
          hFb_box ht1 (hTok.1.1.1.trans (by decide)) (hTok.1.1.2.1.trans (by decide)) hTok.1.1.2.2.1 hTok.1.1.2.2.2 hon
      rw [Nat.add_zero] at hcard
      exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc,
        hcard.trans ((hcost_mono _ _ _ _ _).trans ((Nat.le_add_right _ _).trans
          (hTok.2.trans (Nat.mul_le_mul_left _ (by omega))))), hdisj, hcov, hSspec⟩
  · rw [ite_eq_right hk30]
    obtain ⟨Q₁, hprop₁, hQ₁b, hQ₁j, hQ₁ord⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hk30
    rw [h30_box] at hQ₁b hQ₁j; dsimp only at hQ₁b hQ₁j; rw [h30_sh] at hQ₁ord
    have hrel₁ := isRelPrime_toGeneric_core hF hprop₁
    rcases hQ230_sep with hQ230_on | hsep_bp
    · obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
        g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
          (c1 := (10667, 4667, 0)) (l1 := 31) (deg_cont := 308) (extraSingCost := m0SepExtra T.b1 T.j1 T.t1)
          (addQ230Hi := true) (addDim2 := false) (keepSepPred := fun W => IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_PR0 W)
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
          hF hprop₁ hndvd_Q230 hQ₁b hQ₁j (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
          hQ230_box.1 (fun _ _ h => h) ⟨hQ230_box.1.trans (by decide), hQ230_box.2.1.trans (by decide)⟩
          hQ230_reg (fun _ => hQ230_box) (fun _ => hQ230_on)
          BadPairs_sep hBad_sep hnot_g2_sep hBad_sep_in hExtra_m0
          BadPairs_reg hBad_reg (fun _ => hnot_g2_reg) (fun h => by cases h)
          (fun W hW hgeo hinv hq hsepW hhit => by
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hht : W.height = 2 := K1_13_6_1_2.pair_height
              (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
            have hk1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
              (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
            exact hBad_Q230_reg W hWm.isPrime hht hk1 (hWm.le (Ideal.subset_span (Or.inl rfl))) hq hhit F
              (hWm.le (Ideal.subset_span (Or.inl rfl))) hsepW hinv)
          hFb_box ht1 (hTok.1.1.1.trans (by decide)) (hTok.1.1.2.1.trans (by decide)) hTok.1.1.2.2.1 hTok.1.1.2.2.2 hon
      exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide)) _),
        hcard.trans (hTok.1.2.trans (Nat.mul_le_mul_left _ (by omega))), hdisj, hcov, hSspec⟩
    · obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
        g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
          (c1 := (10667, 4667, 0)) (l1 := 31) (deg_cont := 308) (extraSingCost := 0)
          (addQ230Hi := false) (addDim2 := false) (keepSepPred := fun _ => True)
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
          hF hprop₁ hndvd_Q230 hQ₁b hQ₁j (fun γ hγ hs => hQ₁ord γ (hsub hγ) hs)
          hQ230_box.1 (fun _ _ h => h) ⟨hQ230_box.1.trans (by decide), hQ230_box.2.1.trans (by decide)⟩
          hQ230_reg (fun h => by cases h) (fun h => by cases h)
          BadPairs_sep hBad_sep hnot_g2_sep
          (fun W hW _ _ _ _ _ _ _ _ => ⟨(F, separant F), hsep_bp, (Ideal.mem_minimalPrimesFinset.mp hW).le⟩)
          (fun Γ_x _ _ hx => by
            have hemp : Γ_x = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
              obtain ⟨_, _, _, hnt, _⟩ := hx γ hγ; exact hnt trivial
            rw [hemp, Finset.card_empty])
          BadPairs_reg hBad_reg (fun _ => hnot_g2_reg) (fun h => by cases h)
          (fun W hW hgeo hinv hq hsepW hhit => by
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hht : W.height = 2 := K1_13_6_1_2.pair_height
              (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hWm
            have hk1 : IsKeptSurface B_24K1 W := isKeptSurface_of_geoKept_univ B_24K1
              (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWm.isPrime hht hgeo
            exact hBad_Q230_reg W hWm.isPrime hht hk1 (hWm.le (Ideal.subset_span (Or.inl rfl))) hq hhit F
              (hWm.le (Ideal.subset_span (Or.inl rfl))) hsepW hinv)
          hFb_box ht1 (hTok.1.1.1.trans (by decide)) (hTok.1.1.2.1.trans (by decide)) hTok.1.1.2.2.1 hTok.1.1.2.2.2 hon
      rw [Nat.add_zero] at hcard
      exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide)) _),
        hcard.trans ((hcost_mono _ _ _ _ _).trans ((Nat.le_add_right _ _).trans
          (hTok.1.2.trans (Nat.mul_le_mul_left _ (by omega))))), hdisj, hcov, hSspec⟩

/-- Helper dispatching any `(c1, l1, useEnx)` tile (`c1.1 ≤ 32160`) for a `G230` factor with `(F, Q_PR), (F, sep F) ∈ BadPairs`! -/
private theorem g230_tile_dispatch_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K1 : Bank4Data Γ s) (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q₁ Q_PR : Row 4} (hF : Irreducible F) (hprop₁ : ¬ F ∣ Q₁) (hprop_pr : ¬ F ∣ Q_PR)
    (hFsep_pair : (F, separant F) ∈ BadPairs) (hQPR_pair : (F, Q_PR) ∈ BadPairs)
    (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    {c1 : BJHCap} {l1 b1 j1 t1 rate : ℕ} (useEnx : Bool)
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 32160) (hc1_jcap : c1.2.1 ≤ 15000) (hc1_pr : 4024 ≤ c1.1 ∧ 1679 ≤ c1.2.1)
    (hl1 : 1 ≤ l1) (hl1_cap : l1 ≤ 400)
    (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 120) (hj1_cap : j1 ≤ 45) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hcost : (if useEnx then enxGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2
              else bvpGood2bCost b1 j1 t1 c1 l1 (32160, 13920, 0) 2 4024 false false) ≤
      rate * ((shape F).b + 7 * (shape F).j)) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ rate * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  cases useEnx with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcost
    obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
      g230_bvp_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
        (c1 := c1) (l1 := l1) (deg_cont := 4024) (extraSingCost := 0)
        (addQ230Hi := false) (addDim2 := false) (keepSepPred := fun _ => True)
        hc1_t0 hc1_ch hc1_pos (hc1_bcap.trans (by decide)) hl1 hF hprop₁ hprop_pr hQ₁b hQ₁j hQ₁ord
        hQPR_box.1 (fun _ _ h => h) ⟨hQPR_box.1.trans hc1_pr.1, hQPR_box.2.trans hc1_pr.2⟩ hQPR_ord
        (fun h => by cases h) (fun h => by cases h)
        BadPairs hBad hnot_g2
        (fun W hW _ _ _ _ _ _ _ _ => ⟨(F, separant F), hFsep_pair, (Ideal.mem_minimalPrimesFinset.mp hW).le⟩)
        (fun Γ_x _ _ hx => by
          have hemp : Γ_x = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
            obtain ⟨_, _, _, hnt, _⟩ := hx γ hγ; exact hnt trivial
          rw [hemp, Finset.card_empty])
        BadPairs
        (fun pq hpq => by
          obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
          exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
        (fun _ => hnot_g2) (fun h => by cases h)
        (fun W hW _ _ hq _ _ => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad (F, Q_PR) hQPR_pair
          exact ⟨(F, Q_PR), hQPR_pair, by
            rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
            · exact (Ideal.mem_minimalPrimesFinset.mp hW).le (Ideal.subset_span (Or.inl rfl))
            · exact hq, Or.inl htw2⟩)
        hF_box ht1 hb1_cap hj1_cap ht1_ge h3t1 hon
    rw [Nat.add_zero] at hcard
    exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc1_bcap) _),
      hcard.trans hcost, hdisj, hcov, hSspec⟩
  | true =>
    simp only [↓reduceIte] at hcost
    obtain ⟨Γ_keep, S_keep, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
      g230_enx_good2b_bound_76 hm hsub B_24K1 h1_box h1_sh
        (c1 := c1) (l1 := l1) hc1_t0 hc1_ch hc1_pos (hc1_bcap.trans (by decide)) hc1_jcap hl1 hl1_cap
        BadPairs hBad hnot_g2 hF hprop₁ hprop_pr hQ₁b hQ₁j hQ₁ord
        hFsep_pair hQPR_pair hQPR_box ⟨hQPR_box.1.trans hc1_pr.1, hQPR_box.2.trans hc1_pr.2⟩ hQPR_ord
        hF_box ht1 hb1_cap hj1_cap ht1_ge h3t1 hon
    exact ⟨Γ_keep, S_keep, Γ₂, hksub, hSc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc1_bcap) _),
      hcard.trans hcost, hdisj, hcov, hSspec⟩

/-- 4. `G230_p ∩ B_8K30` (`isPers24BShape2b`, `¬ 24K@60`, `¬ PR@0`): `≤ 1,470 B * W17` + `GoodSurface2b`! -/
theorem g230_dispatch_pnp_R3_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_24K0 B_24K60 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hprop_pr : ¬ F ∣ Q_PR) (hFsep_pair : (F, separant F) ∈ BadPairs) (hQPR_pair : (F, Q_PR) ∈ BadPairs)
    (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ 1470000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rw [hsh]; omega) hkept230
  rw [hsh] at hsh230
  unfold isPers24BShape2b at hpers; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
  have hc1 := List.all_eq_true.mp g230pGood2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp g230pGood2bTiles_ok T hTm
  unfold checkG230pGood2bTile at hTok
  rw [Bool.and_eq_true] at hTok
  have hTs : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400 := by
    simpa only [decide_eq_true_eq] using hTok.1
  have hT2 := hTok.2
  have hw : T.b0 + 7 * T.j0 ≤ (shape F).b + 7 * (shape F).j := by omega
  have hFb : InBox (shape F) ⟨T.b1, T.j1, T.t1⟩ := ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩
  split_ifs at hT2 with hm0 hm1 hm2 hm3 hm6 hm7
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
    rw [h60_box] at hQb hQj; dsimp only at hQb hQj; rw [h60_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := 61) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
    rw [h60_box] at hQb hQj; dsimp only at hQb hQj; rw [h60_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := 61) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h0_box, h0_sym, h0_need]; exact hT2.1)
    rw [h0_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := T.l1) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h0_box, h0_sym, h0_need]; exact hT2.1)
    rw [h0_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := T.l1) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [hPR_box, hPR_sym, hPR_need]; exact hT2.1)
    rw [hPR_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (4024, 1679, 0)) (l1 := T.l1) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [hPR_box, hPR_sym, hPR_need]; exact hT2.1)
    rw [hPR_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (4024, 1679, 0)) (l1 := T.l1) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))

/-- 5. `P30_np` (`¬ isPers24BShape2b`, `G230 ∩ B_8K30`, `¬ 24K@22`): `≤ 1,335 B * W17` + `GoodSurface2b`! -/
theorem g230_dispatch_p30_R3_np_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K30 B_24K0 B_24K22 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F)) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot22 : ¬ IsKeptFactor B_24K22 (toGen F))
    (hprop_pr : ¬ F ∣ Q_PR) (hFsep_pair : (F, separant F) ∈ BadPairs) (hQPR_pair : (F, Q_PR) ∈ BadPairs)
    (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ 1335000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rw [hsh]; omega) hkept230
  have hsh30 := kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero (by rw [hsh]; omega) hkept30
  rw [hsh] at hsh230 hsh30
  have hsh30t := hsh30.2 ht1
  have hnp' : ((shape F).j ≤ 10 && (shape F).t ≤ 3 && (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j) = false := by
    by_contra h; push Not at h; have ht : _ = true := Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have htrue : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
      unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨ht1, ht.1.2⟩, h3t⟩, ht.1.1⟩, ht.2⟩
    rw [htrue] at hnp; exact Bool.noConfusion hnp
  have hc1 := List.all_eq_true.mp p30npGood2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega,
    hnp', Bool.false_eq_true, ↓reduceIte] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp p30npGood2bTiles_ok T hTm
  unfold checkP30npGood2bTile at hTok; rw [Bool.and_eq_true] at hTok
  have hTs : T.b1 ≤ 44 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400 := by
    simpa only [decide_eq_true_eq] using hTok.1
  have hT2 := hTok.2
  have hw : T.b0 + 7 * T.j0 ≤ (shape F).b + 7 * (shape F).j := by omega
  have hFb : InBox (shape F) ⟨T.b1, T.j1, T.t1⟩ := ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩
  split_ifs at hT2 with hm0 hm1 hm2 hm3 hm6 hm7
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K22 hF_gen hnot22
    rw [h22_box] at hQb hQj; dsimp only at hQb hQj; rw [h22_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := 23) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K22 hF_gen hnot22
    rw [h22_box] at hQb hQj; dsimp only at hQb hQj; rw [h22_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := 23) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h0_box, h0_sym, h0_need]; exact hT2.1)
    rw [h0_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := T.l1) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h0_box, h0_sym, h0_need]; exact hT2.1)
    rw [h0_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (32160, 13920, 0)) (l1 := T.l1) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [hPR_box, hPR_sym, hPR_need]; exact hT2.1)
    rw [hPR_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (4024, 1679, 0)) (l1 := T.l1) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [hPR_box, hPR_sym, hPR_need]; exact hT2.1)
    rw [hPR_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (4024, 1679, 0)) (l1 := T.l1) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 (by omega) (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))

/-- 6. ALL `G230 \ B_8K30` (both `pers24B` and `¬ pers24B`, `¬ 8K@30`, `¬ PR@0`): `≤ 1,180 B * W17` + `GoodSurface2b`! -/
theorem g230_dispatch_not30_R3_good2b {w : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K0 B_8K30 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnot30 : ¬ IsKeptFactor B_8K30 (toGen F))
    (hprop_pr : ¬ F ∣ Q_PR) (hFsep_pair : (F, separant F) ∈ BadPairs) (hQPR_pair : (F, Q_PR) ∈ BadPairs)
    (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 ∧
      (Γ_F \ Γ_keep).card ≤ 1180000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_keep = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
        Γ₂ W ⊆ Γ_keep ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rw [hsh]; omega) hkept230
  rw [hsh] at hsh230
  dsimp only [Koala6978.Jet4.Subcase2bCore.linWeight] at hsh230
  have hc1 := List.all_eq_true.mp g230Not30Good2bTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hc1
  have hc2 := List.all_eq_true.mp hc1 ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hc2
  have hc3 := List.all_eq_true.mp hc2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show max 1 (((shape F).j - (shape F).t + 1) / 2) + ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) = (shape F).b by omega] at hc3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hc3
  unfold tileCovers at hTb; simp only [decide_eq_true_eq] at hTb
  have hTok := List.all_eq_true.mp g230Not30Good2bTiles_ok T hTm
  unfold checkG230Not30Good2bTile at hTok; rw [Bool.and_eq_true] at hTok
  have hTs : T.b1 ≤ 120 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400 := by
    simpa only [decide_eq_true_eq] using hTok.1
  have hT2 := hTok.2
  have hw : T.b0 + 7 * T.j0 ≤ (shape F).b + 7 * (shape F).j := by omega
  have hFb : InBox (shape F) ⟨T.b1, T.j1, T.t1⟩ := ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩
  split_ifs at hT2 with hm0 hm1 hm2 hm3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
    rw [h30_box] at hQb hQj; dsimp only at hQb hQj; rw [h30_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (10667, 4667, 0)) (l1 := 31) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 hTs.1 (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
    rw [h30_box] at hQb hQj; dsimp only at hQb hQj; rw [h30_sh] at hQord
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (10667, 4667, 0)) (l1 := 31) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 hTs.1 (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h80_box, h80_sym, h80_need]; exact hT2.1)
    rw [h80_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (10667, 4667, 0)) (l1 := T.l1) (useEnx := false)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 hTs.1 (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hT2
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hTs.2.2.2.2.1
      hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by rw [h80_box, h80_sym, h80_need]; exact hT2.1)
    rw [h80_box] at hQb hQj; dsimp only at hQb hQj
    exact g230_tile_dispatch_good2b hm hsub B_24K1 h1_box h1_sh BadPairs hBad hnot_g2
      hF hprop₁ hprop_pr hFsep_pair hQPR_pair hQPR_box hQPR_ord
      (c1 := (10667, 4667, 0)) (l1 := T.l1) (useEnx := true)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) ⟨by decide, by decide⟩ hTs.2.2.2.2.1 hTs.2.2.2.2.2
      hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs) hFb ht1 hTs.1 (by omega) hTs.2.2.1 hTs.2.2.2.1 hon
      (hT2.2.trans (Nat.mul_le_mul_left _ hw))

end
end Koala6978.Jet4.Subcase2bGood2bDispatch

end
