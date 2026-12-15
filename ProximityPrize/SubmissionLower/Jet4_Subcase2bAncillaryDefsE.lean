import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsA
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAuxDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# `Anchor66` 69.76 Tile Certificates (`Jet4_Subcase2bAncillaryDefsE`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Descent (pr714LayerNeed77)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)

theorem row3_anchor66_ok_a :
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 90 5 (10667, 4667, 0) 56 ≤ 30000000000 * 15 := by decide +kernel
theorem row3_anchor66_ok_b :
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 90 15 (10667, 4667, 0) 56 ≤ 30000000000 * 43 := by decide +kernel
theorem row3_anchor66_ok_c :
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 90 43 (10667, 4667, 0) 56 ≤ 30000000000 * 113 := by decide +kernel

def checkAncNgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (10667, 4667, 0) 56 (10667, 4667, 0) 56 ≤ 45000000000 * w0)

private def ancNgTiles_part0 : List Pr0Tile := [
  ⟨1, 90, 3, 5, 1, 1⟩,
  ⟨2, 90, 6, 8, 1, 2⟩,
  ⟨3, 90, 9, 13, 1, 4⟩,
  ⟨5, 90, 14, 18, 1, 6⟩,
  ⟨7, 90, 19, 23, 1, 7⟩,
  ⟨8, 90, 24, 28, 1, 9⟩,
  ⟨10, 90, 29, 33, 1, 11⟩,
  ⟨12, 90, 34, 36, 1, 12⟩]
private theorem ancNgTiles_part0_ok : ancNgTiles_part0.all checkAncNgTile = true := by decide +kernel

private def ancNgTiles_part1 : List Pr0Tile := [
  ⟨13, 90, 37, 38, 1, 12⟩,
  ⟨13, 51, 39, 41, 1, 13⟩,
  ⟨52, 90, 39, 41, 1, 13⟩,
  ⟨18, 90, 42, 43, 1, 7⟩,
  ⟨14, 52, 42, 43, 8, 14⟩,
  ⟨53, 90, 42, 43, 8, 14⟩]
private theorem ancNgTiles_part1_ok : ancNgTiles_part1.all checkAncNgTile = true := by decide +kernel

def ancNgTiles : List Pr0Tile :=
  ancNgTiles_part0 ++
  ancNgTiles_part1

theorem ancNgTiles_all_ok : ancNgTiles.all checkAncNgTile = true := by
  simp only [ancNgTiles, List.all_append, Bool.and_eq_true, ancNgTiles_part0_ok, ancNgTiles_part1_ok, and_self]


private theorem ancNgTiles_cover_fast :
    checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancNgTiles 41 (fun _ => 90) false = true := by
  decide +kernel

theorem ancNgTiles_cover :
    (List.range 41).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (91 - blo)).all (fun kb =>
          let b := kb + blo
          ancNgTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  rw [List.all_eq_true]; intro kj hkj
  rw [List.all_eq_true]; intro kt hkt
  rw [List.all_eq_true]; intro kb hkb
  rw [List.mem_range] at hkj hkt hkb
  dsimp only at hkt hkb ⊢
  set blo := max 1 ((kj + 3 - (kt + 1) + 1) / 2)
  rcases checkTileCoverJT_point (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancNgTiles 41 (fun _ => 90) false ancNgTiles_cover_fast (b := kb + blo) hkj hkt (by omega) (by omega) with
    ⟨hfalse, _⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · exact absurd hfalse (by decide)
  · rw [List.any_eq_true]
    exact ⟨T, hTm, decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

def checkAncGPersTile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then decide (T.l1 = 1)
   else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (10667, 4667, 0) 56 (10667, 4667, 0) 56 ≤ 75000000000 * w0)

private def ancGPersTiles_part0 : List P8k60Tile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 1⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 1⟩,
  ⟨2, 17, 5, 6, 1, 2, 0, 1⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 1⟩,
  ⟨18, 30, 6, 6, 1, 2, 0, 1⟩,
  ⟨3, 15, 7, 8, 1, 2, 0, 1⟩,
  ⟨16, 27, 7, 7, 1, 2, 0, 1⟩,
  ⟨16, 23, 8, 8, 1, 2, 0, 1⟩]
private theorem ancGPersTiles_part0_ok : ancGPersTiles_part0.all checkAncGPersTile = true := by decide +kernel

private def ancGPersTiles_part1 : List P8k60Tile := [
  ⟨3, 18, 9, 9, 1, 3, 0, 1⟩,
  ⟨4, 11, 10, 10, 1, 3, 0, 1⟩]
private theorem ancGPersTiles_part1_ok : ancGPersTiles_part1.all checkAncGPersTile = true := by decide +kernel

def ancGPersTiles : List P8k60Tile :=
  ancGPersTiles_part0 ++
  ancGPersTiles_part1

theorem ancGPersTiles_all_ok : ancGPersTiles.all checkAncGPersTile = true := by
  simp only [ancGPersTiles, List.all_append, Bool.and_eq_true, ancGPersTiles_part0_ok, ancGPersTiles_part1_ok, and_self]


theorem ancGPersTiles_cover :
    (List.range 8).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          ancGPersTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkAncGNpTile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then decide (T.l1 = 1)
   else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (10667, 4667, 0) 56 (10667, 4667, 0) 56 ≤ 210000000000 * w0)

private def ancGNpTiles_part0 : List P8k60Tile := [
  ⟨31, 90, 3, 6, 1, 2, 0, 1⟩,
  ⟨19, 54, 7, 9, 1, 3, 0, 1⟩,
  ⟨55, 90, 7, 9, 1, 3, 0, 1⟩,
  ⟨4, 47, 10, 11, 1, 3, 0, 1⟩,
  ⟨4, 47, 12, 13, 1, 4, 0, 1⟩,
  ⟨48, 90, 10, 11, 1, 3, 0, 1⟩,
  ⟨48, 69, 12, 13, 1, 4, 0, 1⟩,
  ⟨70, 90, 12, 13, 1, 4, 1, 22⟩]
private theorem ancGNpTiles_part0_ok : ancGNpTiles_part0.all checkAncGNpTile = true := by decide +kernel

private def ancGNpTiles_part1 : List P8k60Tile := [
  ⟨5, 26, 14, 16, 1, 5, 0, 1⟩,
  ⟨27, 47, 14, 16, 1, 5, 0, 1⟩,
  ⟨48, 68, 14, 15, 1, 5, 0, 1⟩,
  ⟨69, 89, 14, 15, 1, 5, 1, 23⟩,
  ⟨48, 66, 16, 16, 1, 5, 0, 1⟩,
  ⟨67, 84, 16, 16, 1, 5, 1, 24⟩,
  ⟨6, 44, 17, 18, 1, 6, 0, 1⟩,
  ⟨7, 25, 19, 20, 1, 6, 0, 1⟩]
private theorem ancGNpTiles_part1_ok : ancGNpTiles_part1.all checkAncGNpTile = true := by decide +kernel

private def ancGNpTiles_part2 : List P8k60Tile := [
  ⟨26, 44, 19, 20, 1, 6, 0, 1⟩,
  ⟨45, 63, 17, 18, 1, 6, 0, 1⟩,
  ⟨64, 82, 17, 18, 1, 6, 1, 24⟩,
  ⟨45, 61, 19, 20, 1, 6, 1, 22⟩,
  ⟨62, 77, 19, 20, 1, 6, 1, 24⟩,
  ⟨7, 38, 21, 22, 1, 7, 0, 1⟩,
  ⟨8, 38, 23, 23, 1, 7, 0, 1⟩,
  ⟨39, 54, 21, 22, 1, 4, 1, 23⟩]
private theorem ancGNpTiles_part2_ok : ancGNpTiles_part2.all checkAncGNpTile = true := by decide +kernel

private def ancGNpTiles_part3 : List P8k60Tile := [
  ⟨55, 70, 21, 22, 1, 4, 1, 24⟩,
  ⟨39, 54, 21, 22, 5, 7, 1, 23⟩,
  ⟨55, 70, 21, 22, 5, 7, 1, 24⟩,
  ⟨39, 62, 23, 23, 1, 7, 1, 24⟩,
  ⟨8, 33, 24, 25, 1, 8, 1, 22⟩,
  ⟨34, 46, 24, 25, 1, 4, 1, 24⟩,
  ⟨47, 58, 24, 25, 1, 4, 1, 25⟩,
  ⟨34, 46, 24, 25, 5, 8, 1, 24⟩]
private theorem ancGNpTiles_part3_ok : ancGNpTiles_part3.all checkAncGNpTile = true := by decide +kernel

private def ancGNpTiles_part4 : List P8k60Tile := [
  ⟨47, 58, 24, 25, 5, 8, 1, 25⟩,
  ⟨11, 28, 26, 27, 1, 5, 1, 24⟩,
  ⟨29, 46, 26, 27, 1, 5, 1, 25⟩,
  ⟨9, 27, 26, 27, 6, 9, 1, 24⟩,
  ⟨28, 46, 26, 27, 6, 9, 1, 25⟩,
  ⟨10, 32, 28, 30, 1, 10, 1, 25⟩]
private theorem ancGNpTiles_part4_ok : ancGNpTiles_part4.all checkAncGNpTile = true := by decide +kernel

def ancGNpTiles : List P8k60Tile :=
  ancGNpTiles_part0 ++
  ancGNpTiles_part1 ++
  ancGNpTiles_part2 ++
  ancGNpTiles_part3 ++
  ancGNpTiles_part4

theorem ancGNpTiles_all_ok : ancGNpTiles.all checkAncGNpTile = true := by
  simp only [ancGNpTiles, List.all_append, Bool.and_eq_true, ancGNpTiles_part0_ok, ancGNpTiles_part1_ok, ancGNpTiles_part2_ok, ancGNpTiles_part3_ok, ancGNpTiles_part4_ok, and_self]


private theorem ancGNpTiles_cover_fast :
    checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancGNpTiles 29 (fun j => min 90 (g230Sh0MaxB j)) true = true := by
  decide +kernel

theorem ancGNpTiles_cover :
    (List.range 29).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := min 90 (g230Sh0MaxB j)
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          if isPers24BShape2b b j t then true
          else ancGNpTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  rw [List.all_eq_true]; intro kj hkj
  rw [List.all_eq_true]; intro kt hkt
  rw [List.all_eq_true]; intro kb hkb
  rw [List.mem_range] at hkj hkt hkb
  dsimp only at hkt hkb ⊢
  set blo := max 1 ((kj + 3 - (kt + 1) + 1) / 2)
  rcases checkTileCoverJT_point (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancGNpTiles 29 (fun j => min 90 (g230Sh0MaxB j)) true ancGNpTiles_cover_fast (b := kb + blo) hkj hkt (by omega) (by omega) with
    ⟨_, hp⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · simp [hp]
  · split_ifs
    · rfl
    · rw [List.any_eq_true]
      exact ⟨T, hTm, decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

end Koala6978.Jet4.Subcase2bAncillaryDefs
