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
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 88 5 (10667, 4667, 0) 61 ≤ 30000000000 * 15 := by decide +kernel
theorem row3_anchor66_ok_b :
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 88 15 (10667, 4667, 0) 61 ≤ 30000000000 * 43 := by decide +kernel
theorem row3_anchor66_ok_c :
    Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 88 41 (10667, 4667, 0) 61 ≤ 30000000000 * 113 := by decide +kernel

def checkAncNgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (10667, 4667, 0) 61 (10667, 4667, 0) 61 ≤ 32000000000 * w0)

def ancNgTiles : List Pr0Tile := [
  ⟨1, 88, 3, 5, 1, 1⟩,
  ⟨2, 88, 6, 7, 1, 2⟩,
  ⟨3, 88, 8, 10, 1, 3⟩,
  ⟨4, 88, 11, 12, 1, 4⟩,
  ⟨5, 88, 13, 15, 1, 5⟩,
  ⟨6, 88, 16, 17, 1, 5⟩,
  ⟨6, 88, 18, 20, 1, 6⟩,
  ⟨7, 88, 21, 22, 1, 7⟩,
  ⟨8, 88, 23, 24, 1, 8⟩,
  ⟨9, 88, 25, 25, 1, 8⟩,
  ⟨9, 88, 26, 27, 1, 9⟩,
  ⟨10, 88, 28, 28, 1, 9⟩,
  ⟨10, 88, 29, 29, 1, 9⟩,
  ⟨10, 49, 30, 30, 1, 10⟩,
  ⟨50, 88, 30, 30, 1, 10⟩,
  ⟨11, 49, 31, 31, 1, 10⟩,
  ⟨50, 88, 31, 31, 1, 10⟩,
  ⟨11, 49, 32, 32, 1, 10⟩,
  ⟨50, 88, 32, 32, 1, 10⟩,
  ⟨11, 49, 33, 33, 1, 11⟩,
  ⟨50, 88, 33, 33, 1, 11⟩,
  ⟨12, 50, 34, 34, 1, 11⟩,
  ⟨51, 88, 34, 34, 1, 11⟩,
  ⟨12, 50, 35, 35, 1, 11⟩,
  ⟨51, 88, 35, 35, 1, 11⟩,
  ⟨12, 50, 36, 36, 1, 12⟩,
  ⟨51, 88, 36, 36, 1, 12⟩,
  ⟨13, 50, 37, 37, 1, 12⟩,
  ⟨51, 88, 37, 37, 1, 12⟩,
  ⟨13, 50, 38, 38, 1, 12⟩,
  ⟨51, 69, 38, 38, 1, 12⟩,
  ⟨70, 88, 38, 38, 1, 12⟩,
  ⟨13, 50, 39, 39, 1, 13⟩,
  ⟨51, 69, 39, 39, 1, 13⟩,
  ⟨70, 88, 39, 39, 1, 13⟩,
  ⟨14, 51, 40, 40, 1, 13⟩,
  ⟨52, 70, 40, 40, 1, 13⟩,
  ⟨71, 88, 40, 40, 1, 13⟩,
  ⟨14, 51, 41, 41, 1, 13⟩,
  ⟨52, 70, 41, 41, 1, 13⟩,
  ⟨71, 79, 41, 41, 1, 13⟩,
  ⟨80, 88, 41, 41, 1, 13⟩
]
private theorem ancNgTiles_ok_0 : ((ancNgTiles.drop 0).take 8).all checkAncNgTile = true := by decide +kernel
private theorem ancNgTiles_ok_1 : ((ancNgTiles.drop 8).take 8).all checkAncNgTile = true := by decide +kernel
private theorem ancNgTiles_ok_2 : ((ancNgTiles.drop 16).take 8).all checkAncNgTile = true := by decide +kernel
private theorem ancNgTiles_ok_3 : ((ancNgTiles.drop 24).take 8).all checkAncNgTile = true := by decide +kernel
private theorem ancNgTiles_ok_4 : ((ancNgTiles.drop 32).take 8).all checkAncNgTile = true := by decide +kernel
private theorem ancNgTiles_ok_5 : ((ancNgTiles.drop 40).take 2).all checkAncNgTile = true := by decide +kernel
theorem ancNgTiles_all_ok : ancNgTiles.all checkAncNgTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : ancNgTiles.length = 42 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 8
  · have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 0).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp ancNgTiles_ok_0 _ hm
  by_cases h1 : i < 16
  · have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 8).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 8, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancNgTiles_ok_1 _ hm
  by_cases h2 : i < 24
  · have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 16).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 16, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancNgTiles_ok_2 _ hm
  by_cases h3 : i < 32
  · have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 24).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancNgTiles_ok_3 _ hm
  by_cases h4 : i < 40
  · have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 32).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 32, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancNgTiles_ok_4 _ hm
  have hm : ancNgTiles[i] ∈ (ancNgTiles.drop 40).take 2 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 40, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp ancNgTiles_ok_5 _ hm
private theorem ancNgTiles_cover_fast :
    checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancNgTiles 39 (fun _ => 88) false = true := by
  decide +kernel

theorem ancNgTiles_cover :
    (List.range 39).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (89 - blo)).all (fun kb =>
          let b := kb + blo
          ancNgTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  rw [List.all_eq_true]; intro kj hkj
  rw [List.all_eq_true]; intro kt hkt
  rw [List.all_eq_true]; intro kb hkb
  rw [List.mem_range] at hkj hkt hkb
  dsimp only at hkt hkb ⊢
  set blo := max 1 ((kj + 3 - (kt + 1) + 1) / 2)
  rcases checkTileCoverJT_point (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancNgTiles 39 (fun _ => 88) false ancNgTiles_cover_fast (b := kb + blo) hkj hkt (by omega) (by omega) with
    ⟨hfalse, _⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · exact absurd hfalse (by decide)
  · rw [List.any_eq_true]
    exact ⟨T, hTm, decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

def checkAncGPersTile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then decide (T.l1 = 1)
   else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (10667, 4667, 0) 61 (10667, 4667, 0) 61 ≤ 56000000000 * w0)

def ancGPersTiles : List P8k60Tile := [
  ⟨1, 19, 3, 3, 1, 1, 0, 1⟩,
  ⟨20, 38, 3, 3, 1, 1, 0, 1⟩,
  ⟨2, 35, 4, 4, 1, 1, 0, 1⟩,
  ⟨2, 17, 5, 5, 1, 1, 0, 1⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 1⟩,
  ⟨2, 15, 6, 6, 1, 2, 0, 1⟩,
  ⟨16, 22, 6, 6, 1, 2, 0, 1⟩,
  ⟨23, 29, 6, 6, 1, 2, 0, 1⟩,
  ⟨3, 14, 7, 7, 1, 2, 0, 1⟩,
  ⟨15, 20, 7, 7, 1, 2, 0, 1⟩,
  ⟨21, 26, 7, 7, 1, 2, 0, 1⟩,
  ⟨3, 13, 8, 8, 1, 2, 0, 1⟩,
  ⟨14, 18, 8, 8, 1, 2, 0, 1⟩,
  ⟨19, 21, 8, 8, 1, 2, 0, 1⟩,
  ⟨22, 22, 8, 8, 1, 2, 0, 1⟩,
  ⟨23, 23, 8, 8, 1, 2, 0, 1⟩,
  ⟨3, 10, 9, 9, 1, 3, 0, 1⟩,
  ⟨11, 14, 9, 9, 1, 3, 0, 1⟩,
  ⟨15, 16, 9, 9, 1, 3, 0, 1⟩,
  ⟨17, 18, 9, 9, 1, 3, 0, 1⟩,
  ⟨4, 11, 10, 10, 1, 3, 0, 1⟩
]
private theorem ancGPersTiles_ok_0 : ((ancGPersTiles.drop 0).take 7).all checkAncGPersTile = true := by decide +kernel
private theorem ancGPersTiles_ok_1 : ((ancGPersTiles.drop 7).take 7).all checkAncGPersTile = true := by decide +kernel
private theorem ancGPersTiles_ok_2 : ((ancGPersTiles.drop 14).take 7).all checkAncGPersTile = true := by decide +kernel
theorem ancGPersTiles_all_ok : ancGPersTiles.all checkAncGPersTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : ancGPersTiles.length = 21 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 7
  · have hm : ancGPersTiles[i] ∈ (ancGPersTiles.drop 0).take 7 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp ancGPersTiles_ok_0 _ hm
  by_cases h1 : i < 14
  · have hm : ancGPersTiles[i] ∈ (ancGPersTiles.drop 7).take 7 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 7, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGPersTiles_ok_1 _ hm
  have hm : ancGPersTiles[i] ∈ (ancGPersTiles.drop 14).take 7 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 14, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp ancGPersTiles_ok_2 _ hm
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
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (10667, 4667, 0) 61 (10667, 4667, 0) 61 ≤ 155000000000 * w0)

def ancGNpTiles : List P8k60Tile := [
  ⟨36, 88, 3, 4, 1, 1, 0, 1⟩,
  ⟨30, 88, 5, 6, 1, 2, 0, 1⟩,
  ⟨27, 88, 7, 7, 1, 2, 0, 1⟩,
  ⟨24, 56, 8, 8, 1, 2, 0, 1⟩,
  ⟨57, 88, 8, 8, 1, 2, 0, 1⟩,
  ⟨19, 53, 9, 9, 1, 3, 0, 1⟩,
  ⟨54, 88, 9, 9, 1, 3, 0, 1⟩,
  ⟨12, 50, 10, 10, 1, 3, 0, 1⟩,
  ⟨51, 88, 10, 10, 1, 3, 0, 1⟩,
  ⟨4, 46, 11, 11, 1, 3, 0, 1⟩,
  ⟨47, 67, 11, 11, 1, 3, 0, 1⟩,
  ⟨68, 88, 11, 11, 1, 3, 0, 1⟩,
  ⟨4, 46, 12, 12, 1, 4, 0, 1⟩,
  ⟨47, 67, 12, 12, 1, 4, 0, 1⟩,
  ⟨68, 88, 12, 12, 1, 4, 0, 1⟩,
  ⟨5, 25, 13, 13, 1, 4, 0, 1⟩,
  ⟨26, 46, 13, 13, 1, 4, 0, 1⟩,
  ⟨47, 67, 13, 13, 1, 4, 0, 1⟩,
  ⟨68, 88, 13, 13, 1, 4, 1, 25⟩,
  ⟨5, 25, 14, 14, 1, 4, 0, 1⟩,
  ⟨26, 46, 14, 14, 1, 4, 0, 1⟩,
  ⟨47, 67, 14, 14, 1, 4, 0, 1⟩,
  ⟨68, 88, 14, 14, 1, 4, 1, 26⟩,
  ⟨5, 25, 15, 15, 1, 5, 0, 1⟩,
  ⟨26, 46, 15, 15, 1, 5, 0, 1⟩,
  ⟨47, 57, 15, 15, 1, 5, 0, 1⟩,
  ⟨58, 67, 15, 15, 1, 5, 0, 1⟩,
  ⟨68, 87, 15, 15, 1, 5, 1, 26⟩,
  ⟨6, 25, 16, 16, 1, 5, 0, 1⟩,
  ⟨26, 45, 16, 16, 1, 5, 0, 1⟩,
  ⟨46, 55, 16, 16, 1, 5, 0, 1⟩,
  ⟨56, 65, 16, 16, 1, 5, 0, 1⟩,
  ⟨66, 75, 16, 16, 1, 5, 1, 26⟩,
  ⟨76, 84, 16, 16, 1, 5, 1, 28⟩,
  ⟨6, 25, 17, 17, 1, 5, 0, 1⟩,
  ⟨26, 44, 17, 17, 1, 5, 0, 1⟩,
  ⟨45, 54, 17, 17, 1, 5, 0, 1⟩,
  ⟨55, 63, 17, 17, 1, 5, 1, 25⟩,
  ⟨64, 73, 17, 17, 1, 5, 1, 27⟩,
  ⟨74, 82, 17, 17, 1, 5, 1, 28⟩,
  ⟨6, 24, 18, 18, 1, 6, 0, 1⟩,
  ⟨25, 43, 18, 18, 1, 6, 0, 1⟩,
  ⟨44, 53, 18, 18, 1, 6, 0, 1⟩,
  ⟨54, 62, 18, 18, 1, 6, 1, 26⟩,
  ⟨63, 71, 18, 18, 1, 6, 1, 27⟩,
  ⟨72, 80, 18, 18, 1, 6, 1, 28⟩,
  ⟨7, 24, 19, 19, 1, 6, 0, 1⟩,
  ⟨25, 42, 19, 19, 1, 6, 0, 1⟩,
  ⟨43, 51, 19, 19, 1, 6, 1, 25⟩,
  ⟨52, 60, 19, 19, 1, 6, 1, 26⟩,
  ⟨61, 69, 19, 19, 1, 6, 1, 27⟩,
  ⟨70, 77, 19, 19, 1, 6, 1, 28⟩,
  ⟨7, 23, 20, 20, 1, 6, 0, 1⟩,
  ⟨24, 40, 20, 20, 1, 6, 1, 24⟩,
  ⟨41, 49, 20, 20, 1, 6, 1, 25⟩,
  ⟨50, 57, 20, 20, 1, 6, 1, 26⟩,
  ⟨58, 65, 20, 20, 1, 6, 1, 27⟩,
  ⟨66, 73, 20, 20, 1, 6, 1, 28⟩,
  ⟨7, 22, 21, 21, 1, 7, 0, 1⟩,
  ⟨23, 38, 21, 21, 1, 7, 1, 24⟩,
  ⟨39, 46, 21, 21, 1, 7, 1, 26⟩,
  ⟨47, 54, 21, 21, 1, 7, 1, 27⟩,
  ⟨55, 62, 21, 21, 1, 7, 1, 27⟩,
  ⟨63, 66, 21, 21, 1, 7, 1, 28⟩,
  ⟨67, 70, 21, 21, 1, 7, 1, 29⟩,
  ⟨8, 22, 22, 22, 1, 7, 0, 1⟩,
  ⟨23, 37, 22, 22, 1, 7, 1, 25⟩,
  ⟨38, 45, 22, 22, 1, 7, 1, 26⟩,
  ⟨46, 52, 22, 22, 1, 7, 1, 27⟩,
  ⟨53, 60, 22, 22, 1, 7, 1, 28⟩,
  ⟨61, 67, 22, 22, 1, 7, 1, 29⟩,
  ⟨8, 21, 23, 23, 1, 7, 0, 1⟩,
  ⟨22, 35, 23, 23, 1, 7, 1, 26⟩,
  ⟨36, 42, 23, 23, 1, 7, 1, 27⟩,
  ⟨43, 49, 23, 23, 1, 7, 1, 27⟩,
  ⟨50, 56, 23, 23, 1, 7, 1, 28⟩,
  ⟨57, 62, 23, 23, 1, 7, 1, 29⟩,
  ⟨8, 20, 24, 24, 1, 8, 0, 1⟩,
  ⟨21, 33, 24, 24, 1, 8, 1, 26⟩,
  ⟨34, 40, 24, 24, 1, 8, 1, 27⟩,
  ⟨41, 46, 24, 24, 1, 8, 1, 28⟩,
  ⟨47, 52, 24, 24, 1, 8, 1, 28⟩,
  ⟨53, 58, 24, 24, 1, 8, 1, 29⟩,
  ⟨9, 30, 25, 25, 1, 8, 1, 26⟩,
  ⟨31, 41, 25, 25, 1, 8, 1, 28⟩,
  ⟨42, 47, 25, 25, 1, 8, 1, 28⟩,
  ⟨48, 52, 25, 25, 1, 8, 1, 29⟩,
  ⟨9, 27, 26, 26, 1, 8, 1, 27⟩,
  ⟨28, 37, 26, 26, 1, 8, 1, 28⟩,
  ⟨38, 46, 26, 26, 1, 8, 1, 29⟩,
  ⟨9, 24, 27, 27, 1, 9, 1, 27⟩,
  ⟨25, 32, 27, 27, 1, 9, 1, 28⟩,
  ⟨33, 40, 27, 27, 1, 9, 1, 29⟩,
  ⟨10, 21, 28, 28, 1, 9, 1, 28⟩,
  ⟨22, 32, 28, 28, 1, 9, 1, 29⟩,
  ⟨10, 24, 29, 29, 1, 9, 1, 28⟩,
  ⟨10, 15, 30, 30, 1, 10, 1, 29⟩
]
private theorem ancGNpTiles_ok_0 : ((ancGNpTiles.drop 0).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_1 : ((ancGNpTiles.drop 8).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_2 : ((ancGNpTiles.drop 16).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_3 : ((ancGNpTiles.drop 24).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_4 : ((ancGNpTiles.drop 32).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_5 : ((ancGNpTiles.drop 40).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_6 : ((ancGNpTiles.drop 48).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_7 : ((ancGNpTiles.drop 56).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_8 : ((ancGNpTiles.drop 64).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_9 : ((ancGNpTiles.drop 72).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_10 : ((ancGNpTiles.drop 80).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_11 : ((ancGNpTiles.drop 88).take 8).all checkAncGNpTile = true := by decide +kernel
private theorem ancGNpTiles_ok_12 : ((ancGNpTiles.drop 96).take 1).all checkAncGNpTile = true := by decide +kernel
theorem ancGNpTiles_all_ok : ancGNpTiles.all checkAncGNpTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : ancGNpTiles.length = 97 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 8
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 0).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_0 _ hm
  by_cases h1 : i < 16
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 8).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 8, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_1 _ hm
  by_cases h2 : i < 24
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 16).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 16, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_2 _ hm
  by_cases h3 : i < 32
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 24).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_3 _ hm
  by_cases h4 : i < 40
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 32).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 32, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_4 _ hm
  by_cases h5 : i < 48
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 40).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 40, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_5 _ hm
  by_cases h6 : i < 56
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 48).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 48, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_6 _ hm
  by_cases h7 : i < 64
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 56).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 56, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_7 _ hm
  by_cases h8 : i < 72
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 64).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 64, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_8 _ hm
  by_cases h9 : i < 80
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 72).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 72, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_9 _ hm
  by_cases h10 : i < 88
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 80).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 80, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_10 _ hm
  by_cases h11 : i < 96
  · have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 88).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 88, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp ancGNpTiles_ok_11 _ hm
  have hm : ancGNpTiles[i] ∈ (ancGNpTiles.drop 96).take 1 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 96, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp ancGNpTiles_ok_12 _ hm
private theorem ancGNpTiles_cover_fast :
    checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      ancGNpTiles 29 (fun j => min 88 (g230Sh0MaxB j)) true = true := by
  decide +kernel

theorem ancGNpTiles_cover :
    (List.range 29).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := min 88 (g230Sh0MaxB j)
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
      ancGNpTiles 29 (fun j => min 88 (g230Sh0MaxB j)) true ancGNpTiles_cover_fast (b := kb + blo) hkj hkt (by omega) (by omega) with
    ⟨_, hp⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · simp [hp]
  · split_ifs
    · rfl
    · rw [List.any_eq_true]
      exact ⟨T, hTm, decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

end Koala6978.Jet4.Subcase2bAncillaryDefs
