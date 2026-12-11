import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2bDefs

set_option autoImplicit false
set_option Elab.async false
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
