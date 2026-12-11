import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# `PR0 \ T1 \ K_200` & `Pers24B \ PR0 \ T1` Tile Certificates (`Jet4_Subcase2bAncillaryDefsA`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Descent (pr714LayerNeed77)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)

structure Pr0Tile where
  b0 : ℕ
  b1 : ℕ
  j0 : ℕ
  j1 : ℕ
  t0 : ℕ
  t1 : ℕ

def checkPr0Tile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 389000000000 * w0)

def persPr0Tiles : List Pr0Tile := [
  ⟨1, 17, 3, 3, 1, 1⟩,
  ⟨18, 33, 3, 3, 1, 1⟩,
  ⟨2, 16, 4, 4, 1, 1⟩,
  ⟨17, 31, 4, 4, 1, 1⟩,
  ⟨2, 15, 5, 5, 1, 1⟩,
  ⟨16, 29, 5, 5, 1, 1⟩,
  ⟨2, 14, 6, 6, 1, 2⟩,
  ⟨15, 20, 6, 6, 1, 2⟩,
  ⟨21, 26, 6, 6, 1, 2⟩,
  ⟨3, 13, 7, 7, 1, 2⟩,
  ⟨14, 18, 7, 7, 1, 2⟩,
  ⟨19, 21, 7, 7, 1, 2⟩,
  ⟨22, 22, 7, 7, 1, 2⟩,
  ⟨23, 23, 7, 7, 1, 2⟩,
  ⟨3, 10, 8, 8, 1, 2⟩,
  ⟨11, 14, 8, 8, 1, 2⟩,
  ⟨15, 16, 8, 8, 1, 2⟩,
  ⟨17, 17, 8, 8, 1, 2⟩,
  ⟨18, 18, 8, 8, 1, 2⟩,
  ⟨3, 7, 9, 9, 1, 3⟩,
  ⟨8, 12, 9, 9, 1, 3⟩
]

private theorem persPr0Tiles_ok_0 : ((persPr0Tiles.drop 0).take 8).all checkPr0Tile = true := by decide +kernel
private theorem persPr0Tiles_ok_1 : ((persPr0Tiles.drop 8).take 8).all checkPr0Tile = true := by decide +kernel
private theorem persPr0Tiles_ok_2 : ((persPr0Tiles.drop 16).take 5).all checkPr0Tile = true := by decide +kernel
theorem persPr0Tiles_all_ok : persPr0Tiles.all checkPr0Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : persPr0Tiles.length = 21 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 8
  · have hm : persPr0Tiles[i] ∈ (persPr0Tiles.drop 0).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp persPr0Tiles_ok_0 _ hm
  by_cases h1 : i < 16
  · have hm : persPr0Tiles[i] ∈ (persPr0Tiles.drop 8).take 8 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 8, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp persPr0Tiles_ok_1 _ hm
  have hm : persPr0Tiles[i] ∈ (persPr0Tiles.drop 16).take 5 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 16, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp persPr0Tiles_ok_2 _ hm

theorem persPr0Tiles_cover :
    (List.range 7).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := pr0Sh0MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          persPr0Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

structure PersNotPr0Tile where
  b0 : ℕ
  b1 : ℕ
  j0 : ℕ
  j1 : ℕ
  t0 : ℕ
  t1 : ℕ
  r1m : ℕ
  r1l : ℕ
  r2m : ℕ
  r2l : ℕ
  r3m : ℕ
  r3l : ℕ

def checkPersNotPr0Tile (T : PersNotPr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  let ok1 :=
    decide (1 ≤ T.r1l ∧ T.r1l ≤ 500) &&
    (if T.r1m == 0 then decide (T.r1l = 1)
     else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l) &&
    decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r1l (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 124000000000 * w0)
  let ok2 :=
    decide (1 ≤ T.r2l ∧ T.r2l ≤ 500) &&
    (if T.r2m == 0 then
       (decide (T.r2l = 1) || checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l) &&
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r2l (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 219000000000 * w0)
     else if T.r2m == 1 then
       (decide (T.r2l ≤ 61) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l) &&
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r2l (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤ 219000000000 * w0)
     else if T.r2m == 2 then
       decide (2 ≤ T.r2l) &&
       checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l &&
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r2l (32160, 13920, 0) 23 (32160, 13920, 0) 23 true ≤ 219000000000 * w0)
     else
       (decide (T.r2l ≤ 61) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l) &&
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r2l (32160, 13920, 0) 23 (32160, 13920, 0) 23 true ≤ 219000000000 * w0))
  let ok3 :=
    decide (1 ≤ T.r3l ∧ T.r3l ≤ 500) &&
    (decide (T.r3l ≤ 61) || checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.r3l) &&
    (if T.r3m == 1 then
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1408000000000 * w0)
     else
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 true ≤ 1408000000000 * w0))
  ok1 && ok2 && ok3

def persNotPr0Tiles : List PersNotPr0Tile := [
  ⟨1, 19, 3, 3, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨20, 38, 3, 3, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨2, 18, 4, 4, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨19, 35, 4, 4, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨2, 17, 5, 5, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 1, 1, 61, 1, 61⟩,
  ⟨2, 15, 6, 6, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨16, 22, 6, 6, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨23, 29, 6, 6, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨3, 14, 7, 7, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨15, 20, 7, 7, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨21, 23, 7, 7, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨24, 26, 7, 7, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨3, 13, 8, 8, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨14, 18, 8, 8, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨19, 21, 8, 8, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨22, 22, 8, 8, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨23, 23, 8, 8, 1, 2, 0, 1, 1, 61, 1, 61⟩,
  ⟨3, 10, 9, 9, 1, 3, 0, 1, 1, 61, 1, 61⟩,
  ⟨11, 14, 9, 9, 1, 3, 0, 1, 1, 61, 1, 61⟩,
  ⟨15, 16, 9, 9, 1, 3, 0, 1, 1, 61, 1, 61⟩,
  ⟨17, 17, 9, 9, 1, 3, 0, 1, 1, 61, 1, 61⟩,
  ⟨18, 18, 9, 9, 1, 3, 0, 1, 1, 61, 1, 61⟩,
  ⟨4, 11, 10, 10, 1, 3, 0, 1, 1, 61, 1, 61⟩
]

private theorem persNotPr0Tiles_ok_0 : ((persNotPr0Tiles.drop 0).take 5).all checkPersNotPr0Tile = true := by decide +kernel
private theorem persNotPr0Tiles_ok_1 : ((persNotPr0Tiles.drop 5).take 5).all checkPersNotPr0Tile = true := by decide +kernel
private theorem persNotPr0Tiles_ok_2 : ((persNotPr0Tiles.drop 10).take 5).all checkPersNotPr0Tile = true := by decide +kernel
private theorem persNotPr0Tiles_ok_3 : ((persNotPr0Tiles.drop 15).take 5).all checkPersNotPr0Tile = true := by decide +kernel
private theorem persNotPr0Tiles_ok_4 : ((persNotPr0Tiles.drop 20).take 4).all checkPersNotPr0Tile = true := by decide +kernel
theorem persNotPr0Tiles_all_ok : persNotPr0Tiles.all checkPersNotPr0Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : persNotPr0Tiles.length = 24 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 5
  · have hm : persNotPr0Tiles[i] ∈ (persNotPr0Tiles.drop 0).take 5 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp persNotPr0Tiles_ok_0 _ hm
  by_cases h1 : i < 10
  · have hm : persNotPr0Tiles[i] ∈ (persNotPr0Tiles.drop 5).take 5 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 5, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp persNotPr0Tiles_ok_1 _ hm
  by_cases h2 : i < 15
  · have hm : persNotPr0Tiles[i] ∈ (persNotPr0Tiles.drop 10).take 5 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 10, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp persNotPr0Tiles_ok_2 _ hm
  by_cases h3 : i < 20
  · have hm : persNotPr0Tiles[i] ∈ (persNotPr0Tiles.drop 15).take 5 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 15, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp persNotPr0Tiles_ok_3 _ hm
  have hm : persNotPr0Tiles[i] ∈ (persNotPr0Tiles.drop 20).take 4 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 20, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp persNotPr0Tiles_ok_4 _ hm

theorem persNotPr0Tiles_cover :
    (List.range 8).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (39 - blo)).all (fun kb =>
          let b := kb + blo
          !isPers24BShape2b b j t ||
          persNotPr0Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

end Koala6978.Jet4.Subcase2bAncillaryDefs
