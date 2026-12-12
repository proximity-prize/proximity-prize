import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2bDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncSupply
/-! Adapted from SinatrasC's graded submission a4fbcd5d. The 69.77 receipt proposals come from the PXI numerical scout. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2b77AncGood2bDefs

open Koala6978.Jet4.Subcase2bAncillaryDefs (p8k30MaxB g230Sh0MaxB)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Descent (pr714LayerNeed77)

open Koala6978.Jet4.Subcase2b77AncSupply (layerSupply77)
open Koala6978.Jet4.Subcase2bGood2bDefs (Good2bTile tileCovers bvpGood2bCost enxGood2bCost g230pGood2bTiles)
def checkG230pGood2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 61) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 61) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerSupply77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerSupply77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else false

def checkP30npGood2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 44 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 23) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 23) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerSupply77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerSupply77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else false

private theorem g230pGood2bTiles_ok_c0 : ((g230pGood2bTiles.drop 0).take 8).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c8 : ((g230pGood2bTiles.drop 8).take 8).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c16 : ((g230pGood2bTiles.drop 16).take 8).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c24 : ((g230pGood2bTiles.drop 24).take 8).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c32 : ((g230pGood2bTiles.drop 32).take 8).all checkG230pGood2bTile = true := by decide +kernel
theorem g230pGood2bTiles_ok : g230pGood2bTiles.all checkG230pGood2bTile = true := by
  have h0 : (g230pGood2bTiles.drop 0).all checkG230pGood2bTile = true := by
    rw [← List.take_append_drop 8 (g230pGood2bTiles.drop 0), List.all_append, g230pGood2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 8 + 0 = 8 by rfl]
    rw [← List.take_append_drop 8 (g230pGood2bTiles.drop 8), List.all_append, g230pGood2bTiles_ok_c8, Bool.true_and, List.drop_drop, show 8 + 8 = 16 by rfl]
    rw [← List.take_append_drop 8 (g230pGood2bTiles.drop 16), List.all_append, g230pGood2bTiles_ok_c16, Bool.true_and, List.drop_drop, show 8 + 16 = 24 by rfl]
    rw [← List.take_append_drop 8 (g230pGood2bTiles.drop 24), List.all_append, g230pGood2bTiles_ok_c24, Bool.true_and, List.drop_drop, show 8 + 24 = 32 by rfl]
    rw [← List.take_append_drop 8 (g230pGood2bTiles.drop 32), List.all_append, g230pGood2bTiles_ok_c32, Bool.true_and]
    decide +kernel
  simpa using h0

private def tiles0 : List Good2bTile := [
  ⟨36, 43, 3, 4, 1, 1, 2, 44⟩,
  ⟨33, 39, 5, 5, 1, 1, 2, 51⟩,
  ⟨30, 32, 6, 6, 1, 1, 2, 46⟩,
  ⟨27, 27, 7, 7, 1, 1, 2, 45⟩,
  ⟨28, 28, 7, 7, 1, 1, 2, 51⟩,
  ⟨29, 29, 7, 7, 1, 1, 2, 58⟩,
  ⟨30, 30, 7, 7, 1, 1, 2, 64⟩,
  ⟨31, 31, 7, 7, 1, 1, 2, 70⟩]
private theorem tiles0_ok : tiles0.all checkP30npGood2bTile = true := by decide +kernel

private def tiles8 : List Good2bTile := [
  ⟨32, 32, 7, 7, 1, 1, 2, 76⟩,
  ⟨33, 37, 6, 7, 1, 1, 2, 67⟩,
  ⟨30, 32, 6, 6, 2, 2, 7, 4⟩,
  ⟨27, 32, 7, 7, 2, 2, 7, 4⟩,
  ⟨33, 37, 6, 7, 2, 2, 7, 6⟩,
  ⟨24, 32, 8, 8, 1, 1, 7, 4⟩,
  ⟨24, 26, 8, 8, 2, 2, 7, 4⟩,
  ⟨27, 27, 8, 8, 2, 2, 2, 65⟩]
private theorem tiles8_ok : tiles8.all checkP30npGood2bTile = true := by decide +kernel

private def tiles16 : List Good2bTile := [
  ⟨28, 28, 8, 8, 2, 2, 2, 70⟩,
  ⟨29, 32, 8, 8, 2, 2, 2, 76⟩,
  ⟨5, 11, 11, 11, 1, 2, 7, 5⟩,
  ⟨12, 17, 10, 11, 1, 1, 7, 4⟩,
  ⟨12, 17, 10, 10, 2, 2, 7, 4⟩,
  ⟨12, 17, 11, 11, 2, 2, 6, 7⟩,
  ⟨5, 13, 12, 12, 1, 2, 2, 72⟩,
  ⟨18, 23, 9, 10, 1, 1, 7, 4⟩]
private theorem tiles16_ok : tiles16.all checkP30npGood2bTile = true := by decide +kernel

private def tiles24 : List Good2bTile := [
  ⟨19, 21, 9, 9, 2, 2, 7, 4⟩,
  ⟨22, 23, 9, 9, 2, 2, 6, 6⟩,
  ⟨18, 23, 10, 10, 2, 2, 6, 7⟩,
  ⟨24, 29, 9, 10, 1, 2, 7, 7⟩,
  ⟨18, 20, 11, 11, 1, 2, 2, 88⟩,
  ⟨4, 10, 11, 11, 3, 3, 7, 4⟩,
  ⟨12, 16, 10, 10, 3, 3, 7, 4⟩,
  ⟨11, 16, 11, 11, 3, 3, 6, 7⟩]
private theorem tiles24_ok : tiles24.all checkP30npGood2bTile = true := by decide +kernel

private def tiles32 : List Good2bTile := [
  ⟨19, 21, 9, 9, 3, 3, 7, 4⟩,
  ⟨22, 23, 9, 9, 3, 3, 6, 6⟩,
  ⟨17, 23, 10, 10, 3, 3, 7, 6⟩,
  ⟨24, 29, 9, 10, 3, 3, 7, 7⟩,
  ⟨17, 20, 11, 11, 3, 3, 2, 85⟩,
  ⟨4, 13, 12, 13, 3, 4, 7, 7⟩]
private theorem tiles32_ok : tiles32.all checkP30npGood2bTile = true := by decide +kernel

def p30npGood2bTiles : List Good2bTile := tiles0 ++ tiles8 ++ tiles16 ++ tiles24 ++ tiles32

theorem p30npGood2bTiles_ok : p30npGood2bTiles.all checkP30npGood2bTile = true := by
  simp only [p30npGood2bTiles, List.all_append, tiles0_ok, tiles8_ok, tiles16_ok, tiles24_ok, tiles32_ok, Bool.true_and]

theorem p30npGood2bTiles_cover :
    (List.range 11).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := min (g230Sh0MaxB j) (p8k30MaxB j)
        (List.range (bhi + 1 - blo)).all (fun db =>
          let b := blo + db
          if j ≤ 10 && t ≤ 3 && b ≤ maxPersistentB24B j then true
          else p30npGood2bTiles.any (fun T => tileCovers T b j t)))) = true := by decide +kernel

end Koala6978.Jet4.Subcase2b77AncGood2bDefs
