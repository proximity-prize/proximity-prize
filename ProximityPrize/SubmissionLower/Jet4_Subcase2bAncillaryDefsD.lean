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
    checkFactorFailBox4 32160 13920 4320 1 11 1 symCount24000 layerNeed24000_6976 22 = true := by decide +kernel

theorem k24_22_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerNeed24000_6976 22) = true := by
  decide +kernel

def p8k30MaxBList : List ℕ := [0, 0, 0, 43, 41, 39, 37, 35, 32, 29, 25, 20, 13, 5]
def p8k30MaxB (j : ℕ) : ℕ := p8k30MaxBList.getD j 0
def p8k30T0MaxBList : List ℕ := [48, 46, 45, 43, 41, 39, 37, 35, 32, 29, 25, 20, 13, 5]
def p8k30T0MaxB (j : ℕ) : ℕ := p8k30T0MaxBList.getD j 0

theorem p8k30_j14_kill :
    checkFactorFailBox4 10667 4667 1390 1 14 1 symCount8000 layerNeed8000 30 = true := by decide +kernel
theorem p8k30_maxB_ok :
    (List.range 11).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 10667 4667 1390 (p8k30MaxB j + 1) j 1 symCount8000 layerNeed8000 30) = true := by decide +kernel
theorem p8k30_w17_le :
    (List.range 11).all (fun k => let j := k + 3; decide (p8k30MaxB j + 7 * j ≤ 97)) = true := by decide +kernel
theorem p8k30_t0_j14_kill :
    checkFactorFailBox4 10667 4667 1390 1 14 0 symCount8000 layerNeed8000 30 = true := by decide +kernel
theorem p8k30_t0_maxB_ok :
    (List.range 14).all (fun j =>
      checkFactorFailBox4 10667 4667 1390 (p8k30T0MaxB j + 1) j 0 symCount8000 layerNeed8000 30) = true := by decide +kernel
theorem p8k30_t0_w17_le :
    (List.range 14).all (fun j => decide (p8k30T0MaxB j + 7 * j ≤ 97)) = true := by decide +kernel

def checkK200Tile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)

def k200Tiles : List Pr0Tile := [
  ⟨1, 17, 3, 3, 1, 1⟩,
  ⟨18, 33, 3, 3, 1, 1⟩,
  ⟨2, 31, 4, 4, 1, 1⟩,
  ⟨2, 15, 5, 5, 1, 1⟩,
  ⟨16, 29, 5, 5, 1, 1⟩,
  ⟨2, 14, 6, 6, 1, 2⟩,
  ⟨15, 20, 6, 6, 1, 2⟩,
  ⟨21, 26, 6, 6, 1, 2⟩,
  ⟨3, 13, 7, 7, 1, 2⟩,
  ⟨14, 18, 7, 7, 1, 2⟩,
  ⟨19, 21, 7, 7, 1, 2⟩,
  ⟨22, 23, 7, 7, 1, 2⟩,
  ⟨3, 10, 8, 8, 1, 2⟩,
  ⟨11, 14, 8, 8, 1, 2⟩,
  ⟨15, 16, 8, 8, 1, 2⟩,
  ⟨17, 17, 8, 8, 1, 2⟩,
  ⟨18, 18, 8, 8, 1, 2⟩,
  ⟨3, 7, 9, 9, 1, 3⟩,
  ⟨8, 12, 9, 9, 1, 3⟩
]
private theorem k200Tiles_ok_0 : ((k200Tiles.drop 0).take 7).all checkK200Tile = true := by decide +kernel
private theorem k200Tiles_ok_1 : ((k200Tiles.drop 7).take 7).all checkK200Tile = true := by decide +kernel
private theorem k200Tiles_ok_2 : ((k200Tiles.drop 14).take 5).all checkK200Tile = true := by decide +kernel
theorem k200Tiles_all_ok : k200Tiles.all checkK200Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : k200Tiles.length = 19 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 7
  · have hm : k200Tiles[i] ∈ (k200Tiles.drop 0).take 7 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp k200Tiles_ok_0 _ hm
  by_cases h1 : i < 14
  · have hm : k200Tiles[i] ∈ (k200Tiles.drop 7).take 7 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 7, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp k200Tiles_ok_1 _ hm
  have hm : k200Tiles[i] ∈ (k200Tiles.drop 14).take 5 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 14, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp k200Tiles_ok_2 _ hm
theorem k200Tiles_cover :
    (List.range 7).all (fun kj =>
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
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 459000000000 * w0)

def p30To22Tiles : List P8k60Tile := [
  ⟨1, 22, 3, 3, 1, 1, 0, 1⟩,
  ⟨23, 43, 3, 3, 1, 1, 0, 1⟩,
  ⟨2, 21, 4, 4, 1, 1, 0, 1⟩,
  ⟨22, 41, 4, 4, 1, 1, 0, 1⟩,
  ⟨2, 20, 5, 5, 1, 1, 0, 1⟩,
  ⟨21, 39, 5, 5, 1, 1, 0, 1⟩,
  ⟨2, 19, 6, 6, 1, 2, 0, 1⟩,
  ⟨20, 28, 6, 6, 1, 2, 0, 1⟩,
  ⟨29, 33, 6, 6, 1, 2, 0, 1⟩,
  ⟨34, 37, 6, 6, 1, 2, 0, 1⟩,
  ⟨3, 11, 7, 7, 1, 2, 0, 1⟩,
  ⟨12, 19, 7, 7, 1, 2, 0, 1⟩,
  ⟨20, 23, 7, 7, 1, 2, 0, 1⟩,
  ⟨24, 27, 7, 7, 1, 2, 0, 1⟩,
  ⟨28, 31, 7, 7, 1, 2, 1, 4⟩,
  ⟨32, 35, 7, 7, 1, 2, 1, 7⟩,
  ⟨3, 10, 8, 8, 1, 2, 0, 1⟩,
  ⟨11, 17, 8, 8, 1, 2, 0, 1⟩,
  ⟨18, 21, 8, 8, 1, 2, 0, 1⟩,
  ⟨22, 23, 8, 8, 1, 2, 0, 1⟩,
  ⟨24, 25, 8, 8, 1, 2, 1, 4⟩,
  ⟨26, 32, 8, 8, 1, 2, 1, 5⟩,
  ⟨3, 9, 9, 9, 1, 3, 0, 1⟩,
  ⟨10, 16, 9, 9, 1, 3, 0, 1⟩,
  ⟨17, 18, 9, 9, 1, 3, 0, 1⟩,
  ⟨19, 20, 9, 9, 1, 3, 1, 4⟩,
  ⟨21, 23, 9, 9, 1, 3, 1, 5⟩,
  ⟨24, 29, 9, 9, 1, 3, 1, 7⟩,
  ⟨4, 9, 10, 10, 1, 3, 0, 1⟩,
  ⟨10, 14, 10, 10, 1, 3, 0, 1⟩,
  ⟨15, 25, 10, 10, 1, 3, 1, 5⟩,
  ⟨4, 8, 11, 11, 1, 3, 1, 4⟩,
  ⟨9, 12, 11, 11, 1, 3, 1, 6⟩,
  ⟨13, 20, 11, 11, 1, 3, 1, 8⟩,
  ⟨4, 13, 12, 13, 1, 4, 1, 7⟩
]
private theorem p30To22Tiles_ok_0 : ((p30To22Tiles.drop 0).take 8).all checkP30To22Tile = true := by decide +kernel
private theorem p30To22Tiles_ok_1 : ((p30To22Tiles.drop 8).take 8).all checkP30To22Tile = true := by decide +kernel
private theorem p30To22Tiles_ok_2 : ((p30To22Tiles.drop 16).take 8).all checkP30To22Tile = true := by decide +kernel
private theorem p30To22Tiles_ok_3 : ((p30To22Tiles.drop 24).take 8).all checkP30To22Tile = true := by decide +kernel
private theorem p30To22Tiles_ok_4 : ((p30To22Tiles.drop 32).take 3).all checkP30To22Tile = true := by decide +kernel
theorem p30To22Tiles_all_ok : p30To22Tiles.all checkP30To22Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : p30To22Tiles.length = 35 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 8
  · have hm : p30To22Tiles[i] ∈ (p30To22Tiles.drop 0).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp p30To22Tiles_ok_0 _ hm
  by_cases h1 : i < 16
  · have hm : p30To22Tiles[i] ∈ (p30To22Tiles.drop 8).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 8, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p30To22Tiles_ok_1 _ hm
  by_cases h2 : i < 24
  · have hm : p30To22Tiles[i] ∈ (p30To22Tiles.drop 16).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 16, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p30To22Tiles_ok_2 _ hm
  by_cases h3 : i < 32
  · have hm : p30To22Tiles[i] ∈ (p30To22Tiles.drop 24).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p30To22Tiles_ok_3 _ hm
  have hm : p30To22Tiles[i] ∈ (p30To22Tiles.drop 32).take 3 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 32, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp p30To22Tiles_ok_4 _ hm
theorem p30To22Tiles_cover :
    (List.range 11).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k30MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          p30To22Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP30R3NpTile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (decide (T.l1 ≤ 23) || checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1) &&
  (if T.m == 1 then
     decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1658000000000 * w0)
   else
     decide (g230EnxSoundCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 true ≤ 1658000000000 * w0))

def p30R3NpTiles : List P8k60Tile := [
  ⟨36, 43, 3, 4, 1, 1, 1, 57⟩,
  ⟨33, 39, 5, 5, 1, 1, 1, 64⟩,
  ⟨30, 37, 6, 6, 1, 2, 1, 60⟩,
  ⟨27, 31, 7, 7, 1, 2, 1, 58⟩,
  ⟨32, 35, 7, 7, 1, 2, 1, 89⟩,
  ⟨24, 28, 8, 8, 1, 2, 1, 61⟩,
  ⟨29, 32, 8, 8, 1, 2, 1, 89⟩,
  ⟨19, 21, 9, 9, 1, 3, 1, 59⟩,
  ⟨22, 24, 9, 9, 1, 3, 1, 73⟩,
  ⟨25, 29, 9, 9, 1, 3, 1, 87⟩,
  ⟨12, 15, 10, 10, 1, 3, 1, 56⟩,
  ⟨16, 18, 10, 10, 1, 3, 1, 72⟩,
  ⟨19, 25, 10, 10, 1, 3, 1, 83⟩,
  ⟨4, 8, 11, 11, 1, 3, 1, 57⟩,
  ⟨9, 12, 11, 11, 1, 3, 1, 73⟩,
  ⟨13, 20, 11, 11, 1, 3, 1, 85⟩,
  ⟨4, 13, 12, 13, 1, 4, 1, 83⟩
]
private theorem p30R3NpTiles_ok_0 : ((p30R3NpTiles.drop 0).take 6).all checkP30R3NpTile = true := by decide +kernel
private theorem p30R3NpTiles_ok_1 : ((p30R3NpTiles.drop 6).take 6).all checkP30R3NpTile = true := by decide +kernel
private theorem p30R3NpTiles_ok_2 : ((p30R3NpTiles.drop 12).take 5).all checkP30R3NpTile = true := by decide +kernel
theorem p30R3NpTiles_all_ok : p30R3NpTiles.all checkP30R3NpTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : p30R3NpTiles.length = 17 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 6
  · have hm : p30R3NpTiles[i] ∈ (p30R3NpTiles.drop 0).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp p30R3NpTiles_ok_0 _ hm
  by_cases h1 : i < 12
  · have hm : p30R3NpTiles[i] ∈ (p30R3NpTiles.drop 6).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 6, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p30R3NpTiles_ok_1 _ hm
  have hm : p30R3NpTiles[i] ∈ (p30R3NpTiles.drop 12).take 5 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 12, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp p30R3NpTiles_ok_2 _ hm
theorem p30R3NpTiles_cover :
    (List.range 11).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k30MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          if isPers24BShape2b b j t then true
          else p30R3NpTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

def checkP30R3NgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)

def p30R3NgTiles : List Pr0Tile := [
  ⟨24, 43, 3, 8, 1, 2⟩,
  ⟨4, 29, 9, 13, 1, 4⟩
]
theorem p30R3NgTiles_all_ok : p30R3NgTiles.all checkP30R3NgTile = true := by decide +kernel
theorem p30R3NgTiles_cover :
    (List.range 11).all (fun kj =>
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
     decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 340000000000 * w0)
   else if T.m == 1 then
     (decide (T.l1 ≤ 31) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1) &&
     decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 340000000000 * w0)
   else if T.m == 2 then
     decide (2 ≤ T.l1) &&
     checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
     decide (g230EnxSoundCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 true ≤ 340000000000 * w0)
   else
     (decide (T.l1 ≤ 31) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1) &&
     decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 true ≤ 340000000000 * w0))

def p60R2Tiles : List P8k60Tile := [
  ⟨1, 34, 3, 3, 1, 1, 1, 31⟩,
  ⟨35, 67, 3, 3, 1, 1, 1, 31⟩,
  ⟨2, 33, 4, 4, 1, 1, 1, 31⟩,
  ⟨34, 65, 4, 4, 1, 1, 1, 31⟩,
  ⟨2, 32, 5, 5, 1, 1, 1, 31⟩,
  ⟨33, 63, 5, 5, 1, 1, 1, 31⟩,
  ⟨2, 17, 6, 6, 1, 2, 1, 31⟩,
  ⟨18, 25, 6, 6, 1, 2, 1, 31⟩,
  ⟨26, 32, 6, 6, 1, 2, 1, 31⟩,
  ⟨33, 47, 6, 6, 1, 2, 0, 6⟩,
  ⟨48, 62, 6, 6, 1, 2, 0, 15⟩,
  ⟨3, 17, 7, 7, 1, 2, 1, 31⟩,
  ⟨18, 24, 7, 7, 1, 2, 1, 31⟩,
  ⟨25, 28, 7, 7, 1, 2, 1, 31⟩,
  ⟨29, 31, 7, 7, 1, 2, 0, 5⟩,
  ⟨32, 46, 7, 7, 1, 2, 0, 7⟩,
  ⟨47, 60, 7, 7, 1, 2, 0, 16⟩,
  ⟨3, 16, 8, 8, 1, 2, 1, 31⟩,
  ⟨17, 23, 8, 8, 1, 2, 1, 31⟩,
  ⟨24, 25, 8, 8, 1, 2, 1, 31⟩,
  ⟨26, 27, 8, 8, 1, 2, 0, 5⟩,
  ⟨28, 30, 8, 8, 1, 2, 0, 7⟩,
  ⟨31, 58, 8, 8, 1, 2, 0, 9⟩,
  ⟨3, 9, 9, 9, 1, 3, 1, 31⟩,
  ⟨10, 16, 9, 9, 1, 3, 1, 31⟩,
  ⟨17, 20, 9, 9, 1, 3, 1, 31⟩,
  ⟨21, 22, 9, 9, 1, 3, 0, 5⟩,
  ⟨23, 23, 9, 9, 1, 3, 0, 6⟩,
  ⟨24, 29, 9, 9, 1, 3, 0, 7⟩,
  ⟨30, 56, 9, 9, 1, 3, 0, 10⟩,
  ⟨4, 10, 10, 10, 1, 3, 1, 31⟩,
  ⟨11, 13, 10, 10, 1, 3, 1, 31⟩,
  ⟨14, 16, 10, 10, 1, 3, 0, 5⟩,
  ⟨17, 22, 10, 10, 1, 3, 0, 6⟩,
  ⟨23, 28, 10, 10, 1, 3, 0, 9⟩,
  ⟨29, 53, 10, 10, 1, 3, 0, 11⟩,
  ⟨4, 9, 11, 11, 1, 3, 1, 31⟩,
  ⟨10, 15, 11, 11, 1, 3, 0, 6⟩,
  ⟨16, 27, 11, 11, 1, 3, 0, 9⟩,
  ⟨28, 51, 11, 11, 1, 3, 0, 13⟩,
  ⟨4, 15, 12, 12, 1, 4, 0, 7⟩,
  ⟨16, 26, 12, 12, 1, 4, 0, 11⟩,
  ⟨27, 48, 12, 12, 1, 4, 0, 14⟩,
  ⟨5, 25, 13, 13, 1, 4, 0, 10⟩,
  ⟨26, 45, 13, 13, 1, 4, 0, 16⟩,
  ⟨5, 42, 14, 15, 1, 5, 0, 13⟩,
  ⟨6, 33, 16, 19, 1, 6, 0, 16⟩
]
private theorem p60R2Tiles_ok_0 : ((p60R2Tiles.drop 0).take 8).all checkP60R2Tile = true := by decide +kernel
private theorem p60R2Tiles_ok_1 : ((p60R2Tiles.drop 8).take 8).all checkP60R2Tile = true := by decide +kernel
private theorem p60R2Tiles_ok_2 : ((p60R2Tiles.drop 16).take 8).all checkP60R2Tile = true := by decide +kernel
private theorem p60R2Tiles_ok_3 : ((p60R2Tiles.drop 24).take 8).all checkP60R2Tile = true := by decide +kernel
private theorem p60R2Tiles_ok_4 : ((p60R2Tiles.drop 32).take 8).all checkP60R2Tile = true := by decide +kernel
private theorem p60R2Tiles_ok_5 : ((p60R2Tiles.drop 40).take 7).all checkP60R2Tile = true := by decide +kernel
theorem p60R2Tiles_all_ok : p60R2Tiles.all checkP60R2Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : p60R2Tiles.length = 47 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 8
  · have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 0).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp p60R2Tiles_ok_0 _ hm
  by_cases h1 : i < 16
  · have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 8).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 8, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p60R2Tiles_ok_1 _ hm
  by_cases h2 : i < 24
  · have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 16).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 16, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p60R2Tiles_ok_2 _ hm
  by_cases h3 : i < 32
  · have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 24).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p60R2Tiles_ok_3 _ hm
  by_cases h4 : i < 40
  · have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 32).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 32, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p60R2Tiles_ok_4 _ hm
  have hm : p60R2Tiles[i] ∈ (p60R2Tiles.drop 40).take 7 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 40, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp p60R2Tiles_ok_5 _ hm
theorem p60R2Tiles_cover :
    (List.range 18).all (fun kj =>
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
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 219000000000 * w0)

def p60R2NgTiles : List Pr0Tile := [
  ⟨1, 67, 3, 5, 1, 1⟩,
  ⟨2, 62, 6, 7, 1, 2⟩,
  ⟨3, 58, 8, 11, 1, 3⟩,
  ⟨4, 48, 12, 19, 1, 6⟩
]
theorem p60R2NgTiles_all_ok : p60R2NgTiles.all checkP60R2NgTile = true := by decide +kernel
theorem p60R2NgTiles_cover :
    (List.range 18).all (fun kj =>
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
