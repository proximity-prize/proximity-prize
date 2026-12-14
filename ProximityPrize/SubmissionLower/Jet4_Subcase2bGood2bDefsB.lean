import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2bDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bGood2bDefsB

open Koala6978.Jet4.Subcase2bAncillaryDefs (g230Sh0MaxB)
open Koala6978.Jet4.Subcase2bGood2bDefs (Good2bTile tileCovers checkG230Not30Good2bTile)

private def g230Not30Good2bTiles_part0 : List Good2bTile := [
  ⟨1, 28, 3, 4, 1, 1, 1, 26⟩,
  ⟨29, 55, 3, 4, 1, 1, 1, 26⟩,
  ⟨2, 28, 5, 6, 1, 2, 1, 26⟩,
  ⟨29, 55, 5, 6, 1, 2, 1, 26⟩,
  ⟨56, 110, 3, 4, 1, 1, 3, 41⟩,
  ⟨56, 107, 5, 6, 1, 2, 3, 45⟩,
  ⟨3, 28, 7, 8, 1, 2, 1, 26⟩,
  ⟨3, 28, 9, 9, 1, 3, 1, 26⟩]
private theorem g230Not30Good2bTiles_part0_ok : g230Not30Good2bTiles_part0.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part1 : List Good2bTile := [
  ⟨29, 41, 7, 8, 1, 2, 1, 26⟩,
  ⟨42, 53, 7, 8, 1, 2, 3, 33⟩,
  ⟨29, 41, 9, 9, 1, 3, 1, 26⟩,
  ⟨42, 53, 9, 9, 1, 3, 3, 39⟩,
  ⟨54, 79, 7, 9, 1, 3, 3, 47⟩,
  ⟨80, 104, 7, 9, 1, 3, 3, 65⟩,
  ⟨4, 15, 10, 11, 1, 3, 1, 26⟩,
  ⟨16, 27, 10, 11, 1, 3, 1, 26⟩]
private theorem g230Not30Good2bTiles_part1_ok : g230Not30Good2bTiles_part1.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part2 : List Good2bTile := [
  ⟨28, 39, 10, 10, 1, 3, 1, 26⟩,
  ⟨28, 39, 11, 11, 1, 3, 3, 30⟩,
  ⟨40, 50, 10, 11, 1, 3, 3, 40⟩,
  ⟨4, 15, 12, 13, 1, 4, 1, 26⟩,
  ⟨16, 27, 12, 12, 1, 4, 1, 26⟩,
  ⟨16, 27, 13, 13, 1, 4, 3, 30⟩,
  ⟨28, 39, 12, 13, 1, 4, 3, 35⟩,
  ⟨40, 50, 12, 13, 1, 4, 3, 45⟩]
private theorem g230Not30Good2bTiles_part2_ok : g230Not30Good2bTiles_part2.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part3 : List Good2bTile := [
  ⟨51, 74, 10, 11, 1, 3, 3, 50⟩,
  ⟨75, 97, 10, 11, 1, 3, 3, 66⟩,
  ⟨51, 72, 12, 13, 1, 4, 3, 54⟩,
  ⟨73, 93, 12, 13, 1, 4, 3, 67⟩,
  ⟨6, 16, 14, 14, 1, 3, 3, 29⟩,
  ⟨17, 26, 14, 14, 1, 3, 3, 36⟩,
  ⟨6, 26, 15, 15, 1, 3, 3, 34⟩,
  ⟨5, 15, 14, 15, 4, 5, 3, 28⟩]
private theorem g230Not30Good2bTiles_part3_ok : g230Not30Good2bTiles_part3.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part4 : List Good2bTile := [
  ⟨16, 26, 14, 15, 4, 5, 3, 35⟩,
  ⟨6, 26, 16, 16, 1, 5, 3, 39⟩,
  ⟨27, 47, 14, 14, 1, 3, 3, 42⟩,
  ⟨27, 47, 15, 15, 1, 3, 3, 46⟩,
  ⟨27, 47, 14, 14, 4, 4, 3, 42⟩,
  ⟨27, 47, 15, 15, 4, 5, 3, 46⟩,
  ⟨27, 47, 16, 16, 1, 5, 3, 49⟩,
  ⟨48, 68, 14, 15, 1, 5, 3, 56⟩]
private theorem g230Not30Good2bTiles_part4_ok : g230Not30Good2bTiles_part4.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part5 : List Good2bTile := [
  ⟨69, 89, 14, 15, 1, 5, 3, 67⟩,
  ⟨48, 66, 16, 16, 1, 5, 3, 60⟩,
  ⟨67, 84, 16, 16, 1, 5, 3, 68⟩,
  ⟨6, 25, 17, 18, 1, 6, 3, 43⟩,
  ⟨26, 44, 17, 18, 1, 6, 3, 52⟩,
  ⟨7, 25, 19, 20, 1, 6, 3, 50⟩,
  ⟨26, 44, 19, 20, 1, 6, 3, 57⟩,
  ⟨45, 63, 17, 18, 1, 6, 3, 60⟩]
private theorem g230Not30Good2bTiles_part5_ok : g230Not30Good2bTiles_part5.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part6 : List Good2bTile := [
  ⟨64, 82, 17, 17, 1, 3, 3, 68⟩,
  ⟨64, 80, 18, 18, 1, 3, 3, 69⟩,
  ⟨64, 82, 17, 17, 4, 5, 3, 68⟩,
  ⟨64, 80, 18, 18, 4, 6, 3, 69⟩,
  ⟨45, 61, 19, 19, 1, 3, 3, 64⟩,
  ⟨45, 61, 20, 20, 1, 3, 3, 66⟩,
  ⟨45, 61, 19, 19, 4, 6, 3, 64⟩,
  ⟨45, 61, 20, 20, 4, 6, 3, 66⟩]
private theorem g230Not30Good2bTiles_part6_ok : g230Not30Good2bTiles_part6.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part7 : List Good2bTile := [
  ⟨62, 77, 19, 19, 1, 3, 3, 70⟩,
  ⟨62, 74, 20, 20, 1, 3, 3, 71⟩,
  ⟨62, 77, 19, 19, 4, 6, 3, 70⟩,
  ⟨62, 74, 20, 20, 4, 6, 3, 71⟩,
  ⟨9, 23, 21, 22, 1, 4, 3, 57⟩,
  ⟨24, 38, 21, 22, 1, 4, 3, 61⟩,
  ⟨7, 22, 21, 22, 5, 7, 3, 56⟩,
  ⟨23, 38, 21, 22, 5, 7, 3, 61⟩]
private theorem g230Not30Good2bTiles_part7_ok : g230Not30Good2bTiles_part7.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part8 : List Good2bTile := [
  ⟨8, 38, 23, 23, 1, 7, 3, 61⟩,
  ⟨39, 54, 21, 22, 1, 4, 3, 65⟩,
  ⟨55, 70, 21, 21, 1, 2, 3, 70⟩,
  ⟨55, 62, 21, 21, 3, 4, 3, 70⟩,
  ⟨63, 70, 21, 21, 3, 4, 3, 72⟩,
  ⟨55, 67, 22, 22, 1, 4, 3, 71⟩,
  ⟨39, 54, 21, 21, 5, 7, 3, 65⟩,
  ⟨39, 54, 22, 22, 5, 7, 3, 67⟩]
private theorem g230Not30Good2bTiles_part8_ok : g230Not30Good2bTiles_part8.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part9 : List Good2bTile := [
  ⟨55, 62, 21, 21, 5, 7, 3, 70⟩,
  ⟨63, 70, 21, 21, 5, 7, 3, 72⟩,
  ⟨55, 67, 22, 22, 5, 7, 3, 71⟩,
  ⟨39, 50, 23, 23, 1, 4, 3, 69⟩,
  ⟨51, 62, 23, 23, 1, 4, 3, 72⟩,
  ⟨39, 50, 23, 23, 5, 7, 3, 69⟩,
  ⟨51, 62, 23, 23, 5, 7, 3, 72⟩,
  ⟨8, 33, 24, 25, 1, 8, 3, 63⟩]
private theorem g230Not30Good2bTiles_part9_ok : g230Not30Good2bTiles_part9.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part10 : List Good2bTile := [
  ⟨34, 46, 24, 25, 1, 4, 3, 69⟩,
  ⟨47, 58, 24, 24, 1, 4, 3, 72⟩,
  ⟨47, 52, 25, 25, 1, 4, 3, 73⟩,
  ⟨34, 46, 24, 25, 5, 8, 3, 69⟩,
  ⟨47, 58, 24, 24, 5, 8, 3, 72⟩,
  ⟨47, 52, 25, 25, 5, 8, 3, 73⟩,
  ⟨11, 28, 26, 27, 1, 5, 3, 67⟩,
  ⟨29, 46, 26, 26, 1, 3, 3, 71⟩]
private theorem g230Not30Good2bTiles_part10_ok : g230Not30Good2bTiles_part10.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part11 : List Good2bTile := [
  ⟨29, 40, 27, 27, 1, 3, 3, 72⟩,
  ⟨29, 46, 26, 26, 4, 5, 3, 71⟩,
  ⟨29, 40, 27, 27, 4, 5, 3, 72⟩,
  ⟨9, 27, 26, 27, 6, 9, 3, 67⟩,
  ⟨28, 46, 26, 26, 6, 8, 3, 71⟩,
  ⟨28, 40, 27, 27, 6, 9, 3, 72⟩,
  ⟨12, 32, 28, 30, 1, 5, 3, 71⟩,
  ⟨10, 32, 28, 29, 6, 9, 3, 70⟩]
private theorem g230Not30Good2bTiles_part11_ok : g230Not30Good2bTiles_part11.all checkG230Not30Good2bTile = true := by decide +kernel

private def g230Not30Good2bTiles_part12 : List Good2bTile := [
  ⟨10, 15, 30, 30, 6, 10, 3, 73⟩]
private theorem g230Not30Good2bTiles_part12_ok : g230Not30Good2bTiles_part12.all checkG230Not30Good2bTile = true := by decide +kernel

def g230Not30Good2bTiles : List Good2bTile :=
  g230Not30Good2bTiles_part0 ++
  g230Not30Good2bTiles_part1 ++
  g230Not30Good2bTiles_part2 ++
  g230Not30Good2bTiles_part3 ++
  g230Not30Good2bTiles_part4 ++
  g230Not30Good2bTiles_part5 ++
  g230Not30Good2bTiles_part6 ++
  g230Not30Good2bTiles_part7 ++
  g230Not30Good2bTiles_part8 ++
  g230Not30Good2bTiles_part9 ++
  g230Not30Good2bTiles_part10 ++
  g230Not30Good2bTiles_part11 ++
  g230Not30Good2bTiles_part12

theorem g230Not30Good2bTiles_ok : g230Not30Good2bTiles.all checkG230Not30Good2bTile = true := by
  simp only [g230Not30Good2bTiles, List.all_append, Bool.and_eq_true, g230Not30Good2bTiles_part0_ok, g230Not30Good2bTiles_part1_ok, g230Not30Good2bTiles_part2_ok, g230Not30Good2bTiles_part3_ok, g230Not30Good2bTiles_part4_ok, g230Not30Good2bTiles_part5_ok, g230Not30Good2bTiles_part6_ok, g230Not30Good2bTiles_part7_ok, g230Not30Good2bTiles_part8_ok, g230Not30Good2bTiles_part9_ok, g230Not30Good2bTiles_part10_ok, g230Not30Good2bTiles_part11_ok, g230Not30Good2bTiles_part12_ok, and_self]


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
