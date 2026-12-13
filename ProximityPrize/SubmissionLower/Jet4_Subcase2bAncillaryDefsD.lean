import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsA

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# Auxiliary 69.76 Tile Certificates — `K_200`, `Pers_8K30`, `P8k60 R2`, & `24K@22 → Pers24B` (`Jet4_Subcase2bAncillaryDefsD`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Descent (pr714LayerNeed77)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)

theorem k24_22_j11_kill :
    checkFactorFailBox4 32160 13920 4320 1 11 1 symCount24000 layerNeed24000_6976 7 = true := by decide +kernel

theorem k24_22_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerNeed24000_6976 7) = true := by
  decide +kernel

def p8k30MaxBList : List ℕ := [0, 0, 0, 45, 43, 41, 39, 37, 35, 32, 28, 24, 18, 10, 2]
def p8k30MaxB (j : ℕ) : ℕ := p8k30MaxBList.getD j 0
def p8k30T0MaxBList : List ℕ := [50, 48, 47, 45, 43, 41, 39, 37, 35, 32, 28, 24, 18, 10, 2]
def p8k30T0MaxB (j : ℕ) : ℕ := p8k30T0MaxBList.getD j 0

theorem p8k30_j14_kill :
    checkFactorFailBox4 10667 4667 1390 1 15 1 symCount8000 layerNeed8000 25 = true := by decide +kernel
theorem p8k30_maxB_ok :
    (List.range 12).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 10667 4667 1390 (p8k30MaxB j + 1) j 1 symCount8000 layerNeed8000 25) = true := by decide +kernel
theorem p8k30_w17_le :
    (List.range 12).all (fun k => let j := k + 3; decide (p8k30MaxB j + 7 * j ≤ 102)) = true := by decide +kernel
theorem p8k30_t0_j14_kill :
    checkFactorFailBox4 10667 4667 1390 1 15 0 symCount8000 layerNeed8000 25 = true := by decide +kernel
theorem p8k30_t0_maxB_ok :
    (List.range 15).all (fun j =>
      checkFactorFailBox4 10667 4667 1390 (p8k30T0MaxB j + 1) j 0 symCount8000 layerNeed8000 25) = true := by decide +kernel
theorem p8k30_t0_w17_le :
    (List.range 15).all (fun j => decide (p8k30T0MaxB j + 7 * j ≤ 102)) = true := by decide +kernel

def checkK200Tile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1500000000000 * w0)

private def k200Tiles_part0 : List Pr0Tile := [
  ⟨1, 18, 3, 4, 1, 1⟩,
  ⟨19, 36, 3, 4, 1, 1⟩,
  ⟨2, 17, 5, 5, 1, 1⟩,
  ⟨2, 17, 6, 6, 1, 2⟩,
  ⟨18, 32, 5, 5, 1, 1⟩,
  ⟨18, 30, 6, 6, 1, 2⟩,
  ⟨3, 14, 7, 7, 1, 2⟩,
  ⟨3, 14, 8, 8, 1, 2⟩]
private theorem k200Tiles_part0_ok : k200Tiles_part0.all checkK200Tile = true := by decide +kernel

private def k200Tiles_part1 : List Pr0Tile := [
  ⟨15, 20, 7, 7, 1, 2⟩,
  ⟨21, 27, 7, 7, 1, 2⟩,
  ⟨15, 19, 8, 8, 1, 2⟩,
  ⟨20, 23, 8, 8, 1, 2⟩,
  ⟨3, 10, 9, 9, 1, 3⟩,
  ⟨11, 17, 9, 9, 1, 3⟩,
  ⟨18, 18, 9, 9, 1, 3⟩,
  ⟨4, 10, 10, 10, 1, 3⟩]
private theorem k200Tiles_part1_ok : k200Tiles_part1.all checkK200Tile = true := by decide +kernel

def k200Tiles : List Pr0Tile :=
  k200Tiles_part0 ++
  k200Tiles_part1

theorem k200Tiles_all_ok : k200Tiles.all checkK200Tile = true := by
  simp only [k200Tiles, List.all_append, Bool.and_eq_true, k200Tiles_part0_ok, k200Tiles_part1_ok, and_self]


theorem k200Tiles_cover :
    (List.range 8).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := pr0Sh0MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          k200Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP30To22Tile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then decide (T.l1 = 1)
   else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 1700000000000 * w0)

private def p30To22Tiles_part0 : List P8k60Tile := [
  ⟨1, 23, 3, 5, 1, 1, 0, 1⟩,
  ⟨24, 45, 3, 5, 1, 1, 0, 1⟩,
  ⟨2, 20, 6, 7, 1, 2, 0, 1⟩,
  ⟨21, 39, 6, 6, 1, 2, 0, 1⟩,
  ⟨21, 29, 7, 7, 1, 2, 0, 1⟩,
  ⟨30, 37, 7, 7, 1, 2, 1, 3⟩,
  ⟨3, 19, 8, 8, 1, 2, 0, 1⟩,
  ⟨20, 27, 8, 8, 1, 2, 0, 1⟩]
private theorem p30To22Tiles_part0_ok : p30To22Tiles_part0.all checkP30To22Tile = true := by decide +kernel

private def p30To22Tiles_part1 : List P8k60Tile := [
  ⟨28, 35, 8, 8, 1, 2, 1, 4⟩,
  ⟨3, 18, 9, 9, 1, 3, 0, 1⟩,
  ⟨4, 17, 10, 10, 1, 3, 0, 1⟩,
  ⟨18, 25, 9, 9, 1, 3, 0, 1⟩,
  ⟨26, 32, 9, 9, 1, 3, 1, 5⟩,
  ⟨18, 28, 10, 10, 1, 3, 1, 4⟩,
  ⟨4, 14, 11, 11, 1, 3, 0, 1⟩,
  ⟨15, 24, 11, 11, 1, 3, 1, 5⟩]
private theorem p30To22Tiles_part1_ok : p30To22Tiles_part1.all checkP30To22Tile = true := by decide +kernel

private def p30To22Tiles_part2 : List P8k60Tile := [
  ⟨4, 18, 12, 13, 1, 4, 1, 4⟩]
private theorem p30To22Tiles_part2_ok : p30To22Tiles_part2.all checkP30To22Tile = true := by decide +kernel

def p30To22Tiles : List P8k60Tile :=
  p30To22Tiles_part0 ++
  p30To22Tiles_part1 ++
  p30To22Tiles_part2

theorem p30To22Tiles_all_ok : p30To22Tiles.all checkP30To22Tile = true := by
  simp only [p30To22Tiles, List.all_append, Bool.and_eq_true, p30To22Tiles_part0_ok, p30To22Tiles_part1_ok, p30To22Tiles_part2_ok, and_self]


theorem p30To22Tiles_cover :
    (List.range 12).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k30MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          p30To22Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP30R3NgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)

private def p30R3NgTiles_part0 : List Pr0Tile := [
  ⟨24, 45, 3, 8, 1, 2⟩,
  ⟨4, 32, 9, 11, 1, 3⟩,
  ⟨4, 18, 12, 13, 1, 4⟩]
private theorem p30R3NgTiles_part0_ok : p30R3NgTiles_part0.all checkP30R3NgTile = true := by decide +kernel

def p30R3NgTiles : List Pr0Tile :=
  p30R3NgTiles_part0

theorem p30R3NgTiles_all_ok : p30R3NgTiles.all checkP30R3NgTile = true := by
  exact p30R3NgTiles_part0_ok


theorem p30R3NgTiles_cover :
    (List.range 12).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k30MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          if isPers24BShape2b b j t then true
          else p30R3NgTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP60R2Tile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then
     (decide (T.l1 = 1) || checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
     decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 900000000000 * w0)
   else if T.m == 1 then
     (decide (T.l1 ≤ 26) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1) &&
     decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 900000000000 * w0)
   else if T.m == 2 then
     decide (2 ≤ T.l1) &&
     checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
     decide (g230EnxSoundCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 true ≤ 900000000000 * w0)
   else
     (decide (T.l1 ≤ 26) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1) &&
     decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 true ≤ 900000000000 * w0))

private def p60R2Tiles_part0 : List P8k60Tile := [
  ⟨1, 36, 3, 5, 1, 1, 1, 26⟩,
  ⟨37, 72, 3, 5, 1, 1, 1, 26⟩,
  ⟨2, 34, 6, 7, 1, 2, 1, 26⟩,
  ⟨35, 67, 6, 7, 1, 2, 1, 26⟩,
  ⟨3, 33, 8, 9, 1, 3, 1, 26⟩,
  ⟨4, 33, 10, 10, 1, 3, 1, 26⟩,
  ⟨34, 63, 8, 10, 1, 3, 0, 7⟩,
  ⟨4, 30, 11, 12, 1, 4, 1, 26⟩]
private theorem p60R2Tiles_part0_ok : p60R2Tiles_part0.all checkP60R2Tile = true := by decide +kernel

private def p60R2Tiles_part1 : List P8k60Tile := [
  ⟨31, 56, 11, 12, 1, 4, 0, 11⟩,
  ⟨5, 51, 13, 15, 1, 5, 0, 7⟩,
  ⟨6, 40, 16, 17, 1, 5, 0, 13⟩,
  ⟨6, 29, 18, 21, 1, 7, 0, 16⟩]
private theorem p60R2Tiles_part1_ok : p60R2Tiles_part1.all checkP60R2Tile = true := by decide +kernel

def p60R2Tiles : List P8k60Tile :=
  p60R2Tiles_part0 ++
  p60R2Tiles_part1

theorem p60R2Tiles_all_ok : p60R2Tiles.all checkP60R2Tile = true := by
  simp only [p60R2Tiles, List.all_append, Bool.and_eq_true, p60R2Tiles_part0_ok, p60R2Tiles_part1_ok, and_self]


theorem p60R2Tiles_cover :
    (List.range 19).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k60MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          p60R2Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP60R2NgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 700000000000 * w0)

private def p60R2NgTiles_part0 : List Pr0Tile := [
  ⟨1, 72, 3, 5, 1, 1⟩,
  ⟨2, 67, 6, 7, 1, 2⟩,
  ⟨3, 63, 8, 12, 1, 4⟩,
  ⟨5, 51, 13, 21, 1, 7⟩]
private theorem p60R2NgTiles_part0_ok : p60R2NgTiles_part0.all checkP60R2NgTile = true := by decide +kernel

def p60R2NgTiles : List Pr0Tile :=
  p60R2NgTiles_part0

theorem p60R2NgTiles_all_ok : p60R2NgTiles.all checkP60R2NgTile = true := by
  exact p60R2NgTiles_part0_ok


theorem p60R2NgTiles_cover :
    (List.range 19).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k60MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          p60R2NgTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

end Koala6978.Jet4.Subcase2bAncillaryDefs
