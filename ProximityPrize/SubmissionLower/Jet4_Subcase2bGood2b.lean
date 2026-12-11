import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBoxUb
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSingRung

set_option Elab.async true
-- merged module: Jet4_Subcase2bAncillaryDefsA
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bAncillaryDefsD
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bGood2bDefs
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bGood2bDefs

open Koala6978.Jet4.Case2C (BJHCap bjhLiftedCap)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp mainSharedCostEnx
  pureSingCost singNiKCost)
open Koala6978.Jet4.Subcase2bAncillaryDefs (pr0Sh0MaxB p8k30MaxB g230Sh0MaxB)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Descent (pr714LayerNeed77)

def singKeepGood2bCost (b1 j1 t1 : ℕ) (addQ230Hi : Bool) : ℕ :=
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
  let cyl := bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824
  let zsep := pureSingCost b1 j1 t1 c0 c0_sep 1 1
  let q230h := if addQ230Hi then pureSingCost b1 j1 t1 c0 (308, 129, 0) 1 1 else 0
  let nik := singNiKCost b1 j1 t1 c0
  let csing := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) + bf * bf + b1
  cyl + zsep + q230h + nik + csing

def bvpGood2bCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ_out deg_cont : ℕ)
    (addQ230Hi addDim2 : Bool) : ℕ :=
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
  let sing_out := pureSingCost b1 j1 t1 c0 c_out lZ_out 1
  let main :=
    if c1 == c_out then
      mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
      bvpTerm c0 c1 c2 c3p c4b 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1)
    else
      mainSharedCostBvp c0 c1 c2 c_out c4b l1 lZ_out +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ_out - 1)) +
      mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
      bvpTerm c0 c1 c2 c3p c4b 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1)
  let cont1 := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * deg_cont) + 2 * 133671 * (bf * deg_cont)
  let dim2 := if addDim2 then 2 * 133671 * (bf * c1.1 + bf * bf) else 0
  sing_out + main + cont1 + dim2 + singKeepGood2bCost b1 j1 t1 addQ230Hi

def enxGood2bCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ_out : ℕ) : ℕ :=
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133669
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
  let sing_out := pureSingCost b1 j1 t1 c0 c_out lZ_out 1
  let ni_pr :=
    mainSharedCostBvp c0 c1 c2 c1 c4b l1 1 +
    bvpTerm c0 c1 c2 c3p c4b 1 +
    (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
    cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * l1)
  let cont := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 4024) + 2 * 133671 * (bf * 4024)
  let enx :=
    mainSharedCostEnx c0 c1 c2 c_out c4E l1 lZ_out +
    (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
    cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ_out - 1))
  sing_out + ni_pr + cont + enx + singKeepGood2bCost b1 j1 t1 false

structure Good2bTile where
  b0 : ℕ
  b1 : ℕ
  j0 : ℕ
  j1 : ℕ
  t0 : ℕ
  t1 : ℕ
  m : ℕ
  l1 : ℕ
  deriving Repr, DecidableEq

def tileCovers (T : Good2bTile) (b j t : ℕ) : Bool :=
  decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1)


def m0SepExtra (b1 j1 t1 : ℕ) : ℕ :=
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  pureSingCost b1 j1 t1 c0 (10667, 4667, 0) 31 1 + pureSingCost b1 j1 t1 c0 (4024, 1679, 0) 1 1

def checkPr0Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 33 ∧ T.j1 ≤ 9 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 32160 false true ≤
    560000000000 * (T.b0 + 7 * T.j0))

def checkK200Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 33 ∧ T.j1 ≤ 9 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 32160 false true ≤
    1430000000000 * (T.b0 + 7 * T.j0))

def checkM0Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 31 (32160, 13920, 0) 2 308 true false + m0SepExtra T.b1 T.j1 T.t1 ≤
    1180000000000 * (T.b0 + 7 * T.j0)) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 308 true false + m0SepExtra T.b1 T.j1 T.t1 ≤
    1470000000000 * (T.b0 + 7 * T.j0))

def checkG230pGood2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 61) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 61) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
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
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 4024 false false ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 23) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 1335000000000 * (T.b0 + 7 * T.j0))
  else false

def checkG230Not30Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 120 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 31) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 31 (32160, 13920, 0) 2 4024 false false ≤ 1180000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 31) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 31 (32160, 13920, 0) 2 ≤ 1180000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1180000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 2 ≤ 1180000000000 * (T.b0 + 7 * T.j0))
  else false

def pr0Good2bTiles : List Good2bTile := [
  ⟨1, 17, 3, 4, 1, 1, 0, 201⟩,
  ⟨2, 9, 5, 6, 1, 2, 0, 201⟩,
  ⟨10, 17, 5, 6, 1, 2, 0, 201⟩,
  ⟨18, 25, 3, 4, 1, 1, 0, 201⟩,
  ⟨26, 29, 3, 3, 1, 1, 0, 201⟩,
  ⟨30, 33, 3, 3, 1, 1, 0, 201⟩,
  ⟨26, 31, 4, 4, 1, 1, 0, 201⟩,
  ⟨18, 23, 5, 6, 1, 1, 0, 201⟩,
  ⟨18, 23, 6, 6, 2, 2, 0, 201⟩,
  ⟨24, 29, 5, 5, 1, 1, 0, 201⟩,
  ⟨24, 26, 6, 6, 1, 1, 0, 201⟩,
  ⟨24, 25, 6, 6, 2, 2, 0, 201⟩,
  ⟨26, 26, 6, 6, 2, 2, 0, 201⟩,
  ⟨3, 13, 7, 8, 1, 2, 0, 201⟩,
  ⟨4, 12, 9, 9, 1, 2, 0, 201⟩,
  ⟨14, 18, 7, 8, 1, 1, 0, 201⟩,
  ⟨19, 23, 7, 7, 1, 1, 0, 201⟩,
  ⟨14, 18, 7, 7, 2, 2, 0, 201⟩,
  ⟨14, 18, 8, 8, 2, 2, 0, 201⟩,
  ⟨19, 21, 7, 7, 2, 2, 0, 201⟩,
  ⟨22, 23, 7, 7, 2, 2, 0, 201⟩,
  ⟨3, 12, 9, 9, 3, 3, 0, 201⟩
]

private theorem pr0Good2bTiles_ok_c0 : ((pr0Good2bTiles.drop 0).take 8).all checkPr0Good2bTile = true := by decide +kernel
private theorem pr0Good2bTiles_ok_c8 : ((pr0Good2bTiles.drop 8).take 8).all checkPr0Good2bTile = true := by decide +kernel
private theorem pr0Good2bTiles_ok_c16 : ((pr0Good2bTiles.drop 16).take 8).all checkPr0Good2bTile = true := by decide +kernel
theorem pr0Good2bTiles_ok : pr0Good2bTiles.all checkPr0Good2bTile = true := by
  have h0 : (pr0Good2bTiles.drop 0).all checkPr0Good2bTile = true := by
    rw [← List.take_append_drop 8 (pr0Good2bTiles.drop 0), List.all_append, pr0Good2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 8 + 0 = 8 by rfl]
    rw [← List.take_append_drop 8 (pr0Good2bTiles.drop 8), List.all_append, pr0Good2bTiles_ok_c8, Bool.true_and, List.drop_drop, show 8 + 8 = 16 by rfl]
    rw [← List.take_append_drop 8 (pr0Good2bTiles.drop 16), List.all_append, pr0Good2bTiles_ok_c16, Bool.true_and]
    decide +kernel
  simpa using h0

def k200Good2bTiles : List Good2bTile := [
  ⟨1, 17, 3, 4, 1, 1, 0, 61⟩,
  ⟨2, 9, 5, 6, 1, 2, 0, 61⟩,
  ⟨10, 17, 5, 6, 1, 2, 0, 61⟩,
  ⟨18, 25, 3, 4, 1, 1, 0, 61⟩,
  ⟨26, 33, 3, 4, 1, 1, 0, 61⟩,
  ⟨18, 23, 5, 6, 1, 1, 0, 61⟩,
  ⟨18, 23, 6, 6, 2, 2, 0, 61⟩,
  ⟨24, 29, 5, 6, 1, 1, 0, 61⟩,
  ⟨24, 26, 6, 6, 2, 2, 0, 61⟩,
  ⟨3, 13, 7, 8, 1, 1, 0, 61⟩,
  ⟨3, 8, 7, 8, 2, 2, 0, 61⟩,
  ⟨9, 13, 7, 8, 2, 2, 0, 61⟩,
  ⟨4, 12, 9, 9, 1, 2, 0, 61⟩,
  ⟨14, 18, 7, 8, 1, 1, 0, 61⟩,
  ⟨19, 23, 7, 7, 1, 1, 0, 61⟩,
  ⟨14, 18, 7, 7, 2, 2, 0, 61⟩,
  ⟨14, 16, 8, 8, 2, 2, 0, 61⟩,
  ⟨17, 18, 8, 8, 2, 2, 0, 61⟩,
  ⟨19, 21, 7, 7, 2, 2, 0, 61⟩,
  ⟨22, 22, 7, 7, 2, 2, 0, 61⟩,
  ⟨23, 23, 7, 7, 2, 2, 0, 61⟩,
  ⟨3, 12, 9, 9, 3, 3, 0, 61⟩
]

private theorem k200Good2bTiles_ok_c0 : ((k200Good2bTiles.drop 0).take 8).all checkK200Good2bTile = true := by decide +kernel
private theorem k200Good2bTiles_ok_c8 : ((k200Good2bTiles.drop 8).take 8).all checkK200Good2bTile = true := by decide +kernel
private theorem k200Good2bTiles_ok_c16 : ((k200Good2bTiles.drop 16).take 8).all checkK200Good2bTile = true := by decide +kernel
theorem k200Good2bTiles_ok : k200Good2bTiles.all checkK200Good2bTile = true := by
  have h0 : (k200Good2bTiles.drop 0).all checkK200Good2bTile = true := by
    rw [← List.take_append_drop 8 (k200Good2bTiles.drop 0), List.all_append, k200Good2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 8 + 0 = 8 by rfl]
    rw [← List.take_append_drop 8 (k200Good2bTiles.drop 8), List.all_append, k200Good2bTiles_ok_c8, Bool.true_and, List.drop_drop, show 8 + 8 = 16 by rfl]
    rw [← List.take_append_drop 8 (k200Good2bTiles.drop 16), List.all_append, k200Good2bTiles_ok_c16, Bool.true_and]
    decide +kernel
  simpa using h0

def m0Good2bTiles : List Good2bTile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 31⟩,
  ⟨2, 10, 5, 6, 1, 2, 0, 31⟩,
  ⟨11, 19, 5, 6, 1, 2, 0, 31⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 31⟩,
  ⟨20, 26, 5, 6, 1, 2, 0, 31⟩,
  ⟨27, 32, 5, 6, 1, 1, 0, 31⟩,
  ⟨27, 29, 6, 6, 2, 2, 0, 31⟩,
  ⟨3, 8, 7, 8, 1, 2, 0, 31⟩,
  ⟨9, 14, 7, 8, 1, 2, 0, 31⟩,
  ⟨4, 14, 9, 10, 1, 1, 0, 31⟩,
  ⟨4, 9, 9, 9, 2, 2, 0, 31⟩,
  ⟨4, 9, 10, 10, 2, 2, 0, 31⟩,
  ⟨10, 14, 9, 9, 2, 2, 0, 31⟩,
  ⟨10, 11, 10, 10, 2, 2, 0, 31⟩,
  ⟨3, 8, 9, 9, 3, 3, 0, 31⟩,
  ⟨4, 8, 10, 10, 3, 3, 0, 31⟩,
  ⟨9, 14, 9, 9, 3, 3, 0, 31⟩,
  ⟨9, 11, 10, 10, 3, 3, 0, 31⟩,
  ⟨15, 20, 7, 8, 1, 1, 0, 31⟩,
  ⟨15, 20, 7, 7, 2, 2, 0, 31⟩,
  ⟨15, 20, 8, 8, 2, 2, 0, 31⟩,
  ⟨21, 26, 7, 8, 1, 1, 0, 31⟩,
  ⟨21, 26, 7, 7, 2, 2, 0, 31⟩,
  ⟨21, 22, 8, 8, 2, 2, 0, 31⟩,
  ⟨23, 23, 8, 8, 2, 2, 0, 31⟩,
  ⟨15, 18, 9, 9, 1, 1, 0, 31⟩,
  ⟨15, 16, 9, 9, 2, 2, 0, 31⟩,
  ⟨17, 17, 9, 9, 2, 2, 0, 31⟩,
  ⟨18, 18, 9, 9, 2, 2, 0, 31⟩,
  ⟨15, 16, 9, 9, 3, 3, 0, 31⟩,
  ⟨17, 17, 9, 9, 3, 3, 0, 31⟩,
  ⟨18, 18, 9, 9, 3, 3, 0, 31⟩
]

private theorem m0Good2bTiles_ok_c0 : ((m0Good2bTiles.drop 0).take 6).all checkM0Good2bTile = true := by decide +kernel
private theorem m0Good2bTiles_ok_c6 : ((m0Good2bTiles.drop 6).take 6).all checkM0Good2bTile = true := by decide +kernel
private theorem m0Good2bTiles_ok_c12 : ((m0Good2bTiles.drop 12).take 6).all checkM0Good2bTile = true := by decide +kernel
private theorem m0Good2bTiles_ok_c18 : ((m0Good2bTiles.drop 18).take 6).all checkM0Good2bTile = true := by decide +kernel
private theorem m0Good2bTiles_ok_c24 : ((m0Good2bTiles.drop 24).take 6).all checkM0Good2bTile = true := by decide +kernel
private theorem m0Good2bTiles_ok_c30 : ((m0Good2bTiles.drop 30).take 6).all checkM0Good2bTile = true := by decide +kernel
theorem m0Good2bTiles_ok : m0Good2bTiles.all checkM0Good2bTile = true := by
  have h0 : (m0Good2bTiles.drop 0).all checkM0Good2bTile = true := by
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 0), List.all_append, m0Good2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 6 + 0 = 6 by rfl]
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 6), List.all_append, m0Good2bTiles_ok_c6, Bool.true_and, List.drop_drop, show 6 + 6 = 12 by rfl]
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 12), List.all_append, m0Good2bTiles_ok_c12, Bool.true_and, List.drop_drop, show 6 + 12 = 18 by rfl]
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 18), List.all_append, m0Good2bTiles_ok_c18, Bool.true_and, List.drop_drop, show 6 + 18 = 24 by rfl]
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 24), List.all_append, m0Good2bTiles_ok_c24, Bool.true_and, List.drop_drop, show 6 + 24 = 30 by rfl]
    rw [← List.take_append_drop 6 (m0Good2bTiles.drop 30), List.all_append, m0Good2bTiles_ok_c30, Bool.true_and]
    decide +kernel
  simpa using h0

def g230pGood2bTiles : List Good2bTile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 61⟩,
  ⟨2, 10, 5, 6, 1, 2, 0, 61⟩,
  ⟨11, 19, 5, 6, 1, 2, 0, 61⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 61⟩,
  ⟨20, 26, 5, 6, 1, 1, 0, 61⟩,
  ⟨20, 26, 6, 6, 2, 2, 0, 61⟩,
  ⟨27, 32, 5, 6, 1, 1, 0, 61⟩,
  ⟨27, 29, 6, 6, 2, 2, 0, 61⟩,
  ⟨3, 8, 7, 8, 1, 2, 0, 61⟩,
  ⟨9, 14, 7, 8, 1, 2, 0, 61⟩,
  ⟨4, 14, 9, 10, 1, 1, 0, 61⟩,
  ⟨4, 9, 9, 9, 2, 2, 0, 61⟩,
  ⟨4, 9, 10, 10, 2, 2, 0, 61⟩,
  ⟨10, 14, 9, 9, 2, 2, 0, 61⟩,
  ⟨10, 11, 10, 10, 2, 2, 0, 61⟩,
  ⟨3, 8, 9, 9, 3, 3, 0, 61⟩,
  ⟨4, 8, 10, 10, 3, 3, 0, 61⟩,
  ⟨9, 14, 9, 9, 3, 3, 0, 61⟩,
  ⟨9, 11, 10, 10, 3, 3, 0, 61⟩,
  ⟨15, 20, 7, 8, 1, 1, 0, 61⟩,
  ⟨15, 20, 7, 7, 2, 2, 0, 61⟩,
  ⟨15, 17, 8, 8, 2, 2, 0, 61⟩,
  ⟨18, 20, 8, 8, 2, 2, 0, 61⟩,
  ⟨21, 26, 7, 8, 1, 1, 0, 61⟩,
  ⟨21, 23, 7, 7, 2, 2, 0, 61⟩,
  ⟨24, 26, 7, 7, 2, 2, 0, 61⟩,
  ⟨21, 22, 8, 8, 2, 2, 0, 61⟩,
  ⟨23, 23, 8, 8, 2, 2, 0, 61⟩,
  ⟨15, 18, 9, 9, 1, 1, 0, 61⟩,
  ⟨15, 16, 9, 9, 2, 2, 0, 61⟩,
  ⟨17, 17, 9, 9, 2, 2, 0, 61⟩,
  ⟨18, 18, 9, 9, 2, 2, 0, 61⟩,
  ⟨15, 16, 9, 9, 3, 3, 0, 61⟩,
  ⟨17, 17, 9, 9, 3, 3, 0, 61⟩,
  ⟨18, 18, 9, 9, 3, 3, 0, 61⟩
]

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

def p30npGood2bTiles : List Good2bTile := [
  ⟨36, 43, 3, 4, 1, 1, 2, 57⟩,
  ⟨33, 39, 5, 5, 1, 1, 2, 64⟩,
  ⟨30, 32, 6, 6, 1, 1, 2, 60⟩,
  ⟨27, 32, 7, 7, 1, 1, 2, 58⟩,
  ⟨33, 37, 6, 7, 1, 1, 2, 80⟩,
  ⟨30, 32, 6, 6, 2, 2, 7, 4⟩,
  ⟨27, 32, 7, 7, 2, 2, 7, 4⟩,
  ⟨33, 37, 6, 7, 2, 2, 7, 6⟩,
  ⟨24, 32, 8, 8, 1, 1, 7, 4⟩,
  ⟨24, 26, 8, 8, 2, 2, 7, 4⟩,
  ⟨27, 28, 8, 8, 2, 2, 2, 78⟩,
  ⟨29, 32, 8, 8, 2, 2, 2, 89⟩,
  ⟨5, 11, 11, 11, 1, 2, 7, 5⟩,
  ⟨12, 17, 10, 11, 1, 1, 7, 4⟩,
  ⟨12, 17, 10, 10, 2, 2, 7, 4⟩,
  ⟨12, 17, 11, 11, 2, 2, 6, 7⟩,
  ⟨5, 13, 12, 12, 1, 2, 2, 86⟩,
  ⟨18, 23, 9, 10, 1, 1, 7, 4⟩,
  ⟨19, 21, 9, 9, 2, 2, 7, 4⟩,
  ⟨22, 23, 9, 9, 2, 2, 6, 6⟩,
  ⟨18, 23, 10, 10, 2, 2, 6, 7⟩,
  ⟨24, 29, 9, 10, 1, 2, 7, 7⟩,
  ⟨18, 20, 11, 11, 1, 2, 2, 101⟩,
  ⟨4, 10, 11, 11, 3, 3, 7, 4⟩,
  ⟨12, 16, 10, 10, 3, 3, 7, 4⟩,
  ⟨11, 16, 11, 11, 3, 3, 6, 7⟩,
  ⟨19, 21, 9, 9, 3, 3, 7, 4⟩,
  ⟨22, 23, 9, 9, 3, 3, 6, 6⟩,
  ⟨17, 23, 10, 10, 3, 3, 7, 6⟩,
  ⟨24, 29, 9, 10, 3, 3, 7, 7⟩,
  ⟨17, 20, 11, 11, 3, 3, 2, 98⟩,
  ⟨4, 13, 12, 13, 3, 4, 7, 7⟩
]

private theorem p30npGood2bTiles_ok_c0 : ((p30npGood2bTiles.drop 0).take 8).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c8 : ((p30npGood2bTiles.drop 8).take 8).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c16 : ((p30npGood2bTiles.drop 16).take 8).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c24 : ((p30npGood2bTiles.drop 24).take 8).all checkP30npGood2bTile = true := by decide +kernel
theorem p30npGood2bTiles_ok : p30npGood2bTiles.all checkP30npGood2bTile = true := by
  have h0 : (p30npGood2bTiles.drop 0).all checkP30npGood2bTile = true := by
    rw [← List.take_append_drop 8 (p30npGood2bTiles.drop 0), List.all_append, p30npGood2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 8 + 0 = 8 by rfl]
    rw [← List.take_append_drop 8 (p30npGood2bTiles.drop 8), List.all_append, p30npGood2bTiles_ok_c8, Bool.true_and, List.drop_drop, show 8 + 8 = 16 by rfl]
    rw [← List.take_append_drop 8 (p30npGood2bTiles.drop 16), List.all_append, p30npGood2bTiles_ok_c16, Bool.true_and, List.drop_drop, show 8 + 16 = 24 by rfl]
    rw [← List.take_append_drop 8 (p30npGood2bTiles.drop 24), List.all_append, p30npGood2bTiles_ok_c24, Bool.true_and]
    decide +kernel
  simpa using h0


theorem pr0Good2bTiles_cover :
    (List.range 7).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (pr0Sh0MaxB j + 1 - blo)).all (fun db =>
          pr0Good2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by decide +kernel

theorem k200Good2bTiles_cover :
    (List.range 7).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (pr0Sh0MaxB j + 1 - blo)).all (fun db =>
          k200Good2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by decide +kernel

theorem m0Good2bTiles_cover :
    (List.range 8).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (maxPersistentB24B j + 1 - blo)).all (fun db =>
          m0Good2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by decide +kernel

theorem g230pGood2bTiles_cover :
    (List.range 8).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := min (g230Sh0MaxB j) (maxPersistentB24B j)
        (List.range (bhi + 1 - blo)).all (fun db =>
          g230pGood2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by decide +kernel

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

end Koala6978.Jet4.Subcase2bGood2bDefs

end

-- merged module: Jet4_Subcase2bGood2b
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

/-!
# `GoodSurface2b` Transfer & `S_keep_sep` Handler (`Jet4_Subcase2bGood2b`)

Provides the core `GoodSurface2b`-exporting infrastructure for Operation Mog-6976:
1. `desc_of_minPrime_pair`, `simpleCut_invariant_of_desc`, `simpleCut_transfer_of_invariant`:
   transfers `Invariant`, `membershipTest ∉ ZP`, and `SimpleCut` between ANY two regular
   elements `g, G ∈ ZP`.
2. `goodSurface2b_of_witness_le500`: constructs `GoodSurface2b hm ZP Γ_Z` from ANY
   (not necessarily irreducible) regular-invariant-noncontinued witness `g : Row 4`
   with `InBox (shape g) ⟨600, 400, 100⟩` and `hdesc`.
3. `sing_keep_good2b_bound_76`: bounds all marks failing `GoodSurface2b` on `S_keep_sep`
   (kept minimal primes of `intersectionIdeal F (separant F)`) by `singKeepGood2bCost`.
-/

namespace Koala6978.Jet4.Subcase2bGood2b

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal markIdeal cycleLength partialFlow)
open K1_13_6_2_4 (oldEmbedding)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open Koala6978.Jet4.Descent (Messages6977 cutCycle_bounds_77 orderAtPrime orderAtPrime_pderiv_ge
  cycleLength_ge_mul_orderAtPrime subcase2c_row1_bound)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhLiftedCap)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq)
open Koala6978.Jet4.Subcase2b (GenJets toGen toGen_injective shape4_toGen GoodSurface2b
  invariant_and_jet_transfer_2b)
open Koala6978.Jet4.Subcase2bRoute (bvpPoly bvpPoly_allowed3)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface IsKeptFactor)
open Koala6978.Jet4.AlgGeo (VanishesTo hasseDeriv coeff_hasseDeriv shiftPoly_hasseDeriv multiOrder)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont invariant_iff_of_mul_not_mem
  membershipTest_mem_iff_of_mul_not_mem bkk_4cut_gen_5D_bvp bkk_4cut_bvp_5D_gen_sub
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm pureSingCost singNiKCost)
open Koala6978.Jet4.Subcase2bSing (sing_prime_dichotomy exists_bank_cut_Weff shape_lowerFlow_le
  shape_separant_le shape_iter_separant_le
  cycleLength_cut_ge_of_vanishesTo
  row4_allowed3_of_box flow_allowed3_of_box
  separant_ne_zero_of_t_pos pure_sing_bound_77 cyl_not_bound_77
  sing_ni_k_bound_77_cov continued_marks_sing_bound_77 coeff3)
open Koala6978.Jet4.Subcase2bSingRung (row1_pad_bound_77)
open Koala6978.Jet4.Subcase2bGood2bDefs (singKeepGood2bCost)
open scoped BigOperators Classical

private theorem allowed3_mono {c1 c2 : BJHCap} (hb : c1.1 ≤ c2.1) (hj : c1.2.1 ≤ c2.2.1) (ht : c1.2.2 ≤ c2.2.2)
    {m : Fin 5 →₀ ℕ} (hm : Allowed3 c1 m) : Allowed3 c2 m :=
  ⟨hm.1.trans hb, hm.2.1.trans hj, hm.2.2.trans ht⟩

private theorem pderiv_eq_zero_of_degreeOf_zero {a : Row 4} {k : Fin 4} (ha : a.degreeOf k = 0) :
    MvPolynomial.pderiv k a = 0 := by
  apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have hz : a.coeff (m + Finsupp.single k 1) = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_degreeOf_of_mem_support k (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [hz, zero_mul]; rfl

private theorem not_dvd_separant_of_irred {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  intro ⟨R, hR⟩
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 ht_lt
  have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
  dsimp only [shape] at h1 hdeg ht1 ⊢; omega

private theorem not_dvd_iter_separant_of_irred {F : Row 4} (hF : Irreducible F)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < (shape F).t) (ht_lt : (shape F).t < K1.p) :
    ¬ F ∣ separant^[k] F := by
  intro ⟨R, hR⟩
  have hne : ∀ m ≤ k, separant^[m] F ≠ 0 ∧ (shape (separant^[m] F)).t = (shape F).t - m := by
    intro m; induction m with
    | zero => intro _; exact ⟨hF.ne_zero, by simp⟩
    | succ r ih =>
      intro hr
      have ⟨hr0, hrt⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hpos : 1 ≤ (shape (separant^[r] F)).t := by omega
      have hlt : (shape (separant^[r] F)).t < K1.p := by omega
      refine ⟨separant_ne_zero_of_t_pos hpos hlt, ?_⟩
      have hle := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape (separant^[r] F)) (shape (separant^[r] F)))).2.2
      have hge : (shape F).t - (r + 1) ≤ (shape (separant (separant^[r] F))).t := by
        obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup (separant^[r] F).support (MvPolynomial.support_nonempty.mpr hr0) (fun s : Fin 4 →₀ ℕ => s 3)
        rw [← MvPolynomial.degreeOf_eq_sup] at hmax
        have hu3 : u 3 = (shape F).t - r := by change (separant^[r] F).degreeOf 3 = _ at hrt; omega
        let u' : Fin 4 →₀ ℕ := u - Finsupp.single 3 1
        have hadd : u' + Finsupp.single 3 1 = u := by ext j; by_cases hj : j = 3 <;> simp [u', hj]; omega
        have hcoeff : (separant (separant^[r] F)).coeff u' ≠ 0 := by
          unfold separant; rw [MvPolynomial.coeff_pderiv, hadd]
          have hu3_eq : ((u' 3 : Polynomial Geom) + 1) = (u 3 : ℕ) := by
            have h1 : u' 3 + 1 = u 3 := by simp [u']; omega
            rw [← h1, Nat.cast_add, Nat.cast_one]
          rw [hu3_eq]
          have hch : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
          have hcn : ((u 3 : ℕ) : Polynomial Geom) ≠ 0 := fun hz => by
            have h2 := congrArg (fun p : Polynomial Geom => p.coeff 0) hz
            simp only [Polynomial.coeff_natCast_ite, ↓reduceIte, Polynomial.coeff_zero] at h2
            have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff Geom K1.p (u 3)).mp h2); omega
          exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) hcn
        have hle' := MvPolynomial.le_degreeOf_of_mem_support (3 : Fin 4) (MvPolynomial.mem_support_iff.mpr hcoeff)
        change _ ≤ (separant (separant^[r] F)).degreeOf 3; simp [u'] at hle'; omega
      dsimp only [shape] at hle hge hrt ⊢; omega
  have ⟨hk0, hkt⟩ := hne k le_rfl
  have hR0 : R ≠ 0 := fun h0 => hk0 (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg; dsimp only [shape] at hkt hk2 ⊢; omega

private theorem orderAt_one_of_atJet_zero {P : Row 4} {S : Polynomial Geom} (h0 : atJet P S = 0) :
    OrderAt P S 1 := fun m hm => by
  by_contra hlt
  have hm0 : m = 0 := by
    ext i; by_contra hi
    have : 1 ≤ m.sum fun _ c => c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  subst hm0
  have hev : atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hm hlt
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul,
        map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  exact MvPolynomial.mem_support_iff.mp hm (hev.symm.trans h0)

private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q) {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
    (intersectionIdeal F Q).IsMinimalPrime W := by
  have hle : intersectionIdeal F Q ≤ W := by
    rw [intersectionIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption
  obtain ⟨P, hPm, hPW⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hPht : P.height = 2 := K1_13_6_1_2.pair_height
    (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel hPm
  have hPeq : P = W := by
    have : P.IsPrime := hPm.isPrime; have : W.IsPrime := hWp
    by_contra hne
    have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hPW hne)
    rw [hPht, hWht] at hlt; exact lt_irrefl _ hlt
  rwa [← hPeq]

private theorem atJet_lowerFlow_eq_zero_r {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have haux0 : atJet f_aux S = 0 := by simp [f_aux, atJet, K1_13.jet]
  have haux_reg : K1_13_7.RegularAt f_aux S := by
    unfold K1_13_7.RegularAt
    have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by simp [f_aux, MvPolynomial.pderiv_X]
    rw [hpd]; simp [atJet]
  exact eval_lowerFlow (f := f_aux) haux0 haux_reg ((eval_liftLower q S).symm.trans hq)

private theorem bvpPoly_allowed3_mono_r {p : Shape} {g : Row 4} {c : BJHCap}
    (hp : K1_13_7_1.Chamber p) (hpt : 1 ≤ p.t) (hg : InBox (shape g) p) {M_lim L : ℕ} (hML : M_lim ≤ L + 5)
    (hb : (bjhLiftedCap p L).1 ≤ c.1) (hj : (bjhLiftedCap p L).2.1 ≤ c.2.1) (ht : (bjhLiftedCap p L).2.2 ≤ c.2.2)
    (x y : K) : ∀ m ∈ (bvpPoly M_lim g L x y).support, Allowed3 c m :=
  fun m hm => allowed3_mono hb hj ht (bvpPoly_allowed3 hp hpt hg hML x y m hm)

/-! ### Section 1: Descent, `SimpleCut` Transfer, & `goodSurface2b_of_witness_le500` -/

theorem desc_of_minPrime_pair {A B : Row 4} {ZP : K1_13_6_3.JetIdeal}
    (hA : Irreducible A) (hAt : 1 ≤ (shape A).t) (hndvd : ¬ A ∣ B)
    (hprod : (shape A).b * (shape B).b < K1.p)
    (hz : (intersectionIdeal A B).IsMinimalPrime ZP) :
    (ZP.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = ZP := by
  have hcb := cutCycle_bounds_77 hA hAt hndvd
  have hlen : cycleLength (intersectionIdeal A B) ZP hz.isPrime < (K1.p : ℕ∞) :=
    lt_of_le_of_lt (hcb.1 ZP hz).2.2 (ENat.natCast_lt_natCast.mpr hprod)
  exact K1_13_6_3_1_1.proof A B ZP hz hlen

private theorem simple_saturation_of_desc (g : Row 4) (surface P : K1_13_6_3.JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : K1_13_6_3.SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo,
      ∃ s ∉ P.comap K1_13_6_3_1.sepToGeo,
        s * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl); infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (K1_13_6.membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

theorem simpleCut_invariant_of_desc {f : Row 4} {surface P : K1_13_6_3.JetIdeal}
    (hZ : surface.IsPrime)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsep : toGeneric (separant f) ∉ surface) (hI : Invariant f surface)
    (hcut : K1_13_6_3.SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)
  have : T.IsPrime := hZ.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hZ hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_of_desc f surface P hdesc hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD K1_13.taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (K1_13_6.nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]; exact hcut.next
  change K1_13_6_3_1.rowToSep (K1_13_6.jetNumerator f (K1_13.taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD K1_13.taylorLength] at hnext
  change s * D e - (↑(2 * K1_13.taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P; rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]; change K1_13_6_3_1.rowToSep (K1_13_6.flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

theorem jetNumerator_congr_mod_prime_good {F g : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hFZ : toGeneric F ∈ ZP) (hsepF : toGeneric (separant F) ∉ ZP) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepg : toGeneric (separant g) ∉ ZP) :
    Invariant g ZP ∧
    ∀ n : ℕ, toGeneric (separant F) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator g n) -
      toGeneric (separant g) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator F n) ∈ ZP := by
  let _ : ZP.IsPrime := hZ
  have hinvg : Invariant g ZP := (invariant_and_jet_transfer_2b hZ hFZ hsepF hinvF hgZ hsepg).1
  refine ⟨hinvg, fun n => ?_⟩
  obtain ⟨DF, _, _, hactF⟩ := K1_13_6_3_2_1.proof F ZP hZ hFZ hsepF hinvF
  obtain ⟨Dg, _, _, hactg⟩ := K1_13_6_3_2_1.proof g ZP hZ hgZ hsepg hinvg
  let e := K1_13_6_3_2.rowAt ZP
  have hsepF_ne : e (separant F) ≠ 0 := fun h0 => hsepF ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hsepg_ne : e (separant g) ≠ 0 := fun h0 => hsepg ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hfg : toGeneric (K1_13_6.flowNumerator F g) ∈ ZP := hinvF g hgZ
  have haction_eq (U : Row 4) : Dg (e U) = DF (e U) := by
    have h0 : e (K1_13_6.flowNumerator F g) = 0 := (K1_13_6_3_2.rowAt_eq_zero ZP _).mpr hfg
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have he := congrArg e hid
    simp only [map_mul, map_sub, h0, mul_zero, sub_zero] at he
    apply mul_left_cancel₀ (mul_ne_zero hsepF_ne hsepg_ne)
    calc e (separant F) * e (separant g) * Dg (e U)
        = e (separant F) * (e (separant g) * Dg (e U)) := by ring
      _ = e (separant F) * e (K1_13_6.flowNumerator g U) := by rw [hactg U]
      _ = e (separant g) * e (K1_13_6.flowNumerator F U) := he
      _ = e (separant g) * (e (separant F) * DF (e U)) := by rw [hactF U]
      _ = e (separant F) * e (separant g) * DF (e U) := by ring
  have hiter_eq : ∀ k : ℕ, ((Dg : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) =
      ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hdiv : ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
          (K1_13_6_3_2.jetCoordinate e 0) =
          e (K1_13_6.jetNumerator F k) / e (separant F) ^ (2 * k) := by
        rw [K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, mul_div_cancel_left₀ _ (pow_ne_zero _ hsepF_ne)]
      rw [hdiv]
      set num := e (K1_13_6.jetNumerator F k)
      set den := e (separant F) ^ (2 * k)
      have hden_ne : den ≠ 0 := pow_ne_zero _ hsepF_ne
      have hD_quot (D : Derivation Geom (K1_13_6_3_2.ContractedField ZP) (K1_13_6_3_2.ContractedField ZP)) :
          D (num / den) = (den * D num - num * D den) / (den * den) := by
        have h1 : num = (num / den) * den := (div_mul_cancel₀ num hden_ne).symm
        have h2 := congrArg D h1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
        rw [eq_div_iff (mul_ne_zero hden_ne hden_ne)]
        linear_combination -den * h2 + D den * h1
      have hD_den : Dg den = DF den := by
        dsimp only [den]; rw [Derivation.leibniz_pow, Derivation.leibniz_pow, haction_eq (separant F)]
      rw [hD_quot Dg, hD_quot DF, hD_den, haction_eq (K1_13_6.jetNumerator F k)]
  have hdiff_row : e (separant F ^ (2 * n) * K1_13_6.jetNumerator g n -
      separant g ^ (2 * n) * K1_13_6.jetNumerator F n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow,
      K1_13_6_3_2.jetNumerator_eq_iterate e g Dg hactg,
      K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, hiter_eq n]; ring
  have hmem := (K1_13_6_3_2.rowAt_eq_zero ZP _).mp hdiff_row
  simpa only [toGeneric, map_sub, map_mul, map_pow] using hmem

theorem simpleCut_transfer_of_invariant {F g : Row 4} {ZP C : K1_13_6_3.JetIdeal}
    (hZ : ZP.IsPrime) (hC : C.IsPrime) (hZC : ZP ≤ C)
    (hFZ : toGeneric F ∈ ZP) (hsepFC : toGeneric (separant F) ∉ C) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepgC : toGeneric (separant g) ∉ C) :
    K1_13_6_3.SimpleCut g ZP C ↔ K1_13_6_3.SimpleCut F ZP C := by
  let _ : ZP.IsPrime := hZ
  let _ : C.IsPrime := hC
  have hsepFZ : toGeneric (separant F) ∉ ZP := fun h => hsepFC (hZC h)
  have hsepgZ : toGeneric (separant g) ∉ ZP := fun h => hsepgC (hZC h)
  obtain ⟨_, hcongr⟩ := jetNumerator_congr_mod_prime_good hZ hFZ hsepFZ hinvF hgZ hsepgZ
  have hmem_congr := hcongr K1_13.taylorLength
  have hmem_iff (P : Ideal GeoJets) (hP : P.IsPrime) (hZP : ZP ≤ P)
      (hsF : toGeneric (separant F) ∉ P) (hsg : toGeneric (separant g) ∉ P) :
      toGeneric (K1_13_6.membershipTest g) ∈ P ↔ toGeneric (K1_13_6.membershipTest F) ∈ P := by
    have hdiff : toGeneric (separant F) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest g) -
        toGeneric (separant g) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest F) ∈ P :=
      hZP hmem_congr
    have hsFp : toGeneric (separant F) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsF (hP.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsg (hP.mem_of_pow_mem _ h)
    constructor
    · intro hg; exact (hP.mem_or_mem ((P.sub_mem_iff_right (P.mul_mem_left _ hg)).mp hdiff)).resolve_left hsgp
    · intro hF; exact (hP.mem_or_mem ((P.sub_mem_iff_left (P.mul_mem_left _ hF)).mp hdiff)).resolve_left hsFp
  have hnext_iff : toGeneric (K1_13_6.nextTest g) ∈ C ↔ toGeneric (K1_13_6.nextTest F) ∈ C := by
    have hdiff := hZC (hcongr (K1_13.taylorLength + 1))
    have hsFp : toGeneric (separant F) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepFC (hC.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepgC (hC.mem_of_pow_mem _ h)
    constructor
    · intro hg; exact (hC.mem_or_mem ((C.sub_mem_iff_right (C.mul_mem_left _ hg)).mp hdiff)).resolve_left hsgp
    · intro hF; exact (hC.mem_or_mem ((C.sub_mem_iff_left (C.mul_mem_left _ hF)).mp hdiff)).resolve_left hsFp
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets R
  have hmap_eq : (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ =
      (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ := by
    have huF : IsUnit (φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepFC).pow _
    have hug : IsUnit (φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepgC).pow _
    have hZmap : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) -
        φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈ ZP.map φ := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact Ideal.mem_map_of_mem φ hmem_congr
    apply le_antisymm
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ :=
        (((divisorIdeal ZP (K1_13_6.membershipTest F)).map φ).sub_mem_iff_left (Ideal.mul_mem_left _ _
          (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))).mp
          (Ideal.map_mono le_sup_left hZmap)
      obtain ⟨uF, huF_eq⟩ := huF
      have h2 := Ideal.mul_mem_left _ ((uF⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← huF_eq, Units.inv_mul, one_mul] at h2
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ :=
        (((divisorIdeal ZP (K1_13_6.membershipTest g)).map φ).sub_mem_iff_right (Ideal.mul_mem_left _ _
          (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))).mp
          (Ideal.map_mono le_sup_left hZmap)
      obtain ⟨ug, hug_eq⟩ := hug
      have h2 := Ideal.mul_mem_left _ ((ug⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← hug_eq, Units.inv_mul, one_mul] at h2
  have hlen_eq : K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C hC =
      K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest F)) C hC := by
    unfold K1_13_6.cycleLength; dsimp only; rw [hmap_eq]
  have hmin_iff : (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ↔
      (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C := by
    constructor <;> intro hmin
    · refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr ((hmem_iff C hC hZC hsepFC hsepgC).mp
        (hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro Q ⟨hQ, hQF⟩ hQC
      have hZQ : ZP ≤ Q := le_sup_left.trans hQF
      exact hmin.2 ⟨hQ, sup_le hZQ (Ideal.span_singleton_le_iff_mem _ |>.mpr
        ((hmem_iff Q hQ hZQ (fun h => hsepFC (hQC h)) (fun h => hsepgC (hQC h))).mpr
          (hQF (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩ hQC
    · refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr ((hmem_iff C hC hZC hsepFC hsepgC).mpr
        (hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro Q ⟨hQ, hQg⟩ hQC
      have hZQ : ZP ≤ Q := le_sup_left.trans hQg
      exact hmin.2 ⟨hQ, sup_le hZQ (Ideal.span_singleton_le_iff_mem _ |>.mpr
        ((hmem_iff Q hQ hZQ (fun h => hsepFC (hQC h)) (fun h => hsepgC (hQC h))).mp
          (hQg (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩ hQC
  constructor
  · rintro ⟨hprop, hmin, hlen, hnext⟩
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mpr hprop, hmin_iff.mp hmin, hlen_eq ▸ hlen, hnext_iff.mp hnext⟩
  · rintro ⟨hprop, hmin, hlen, hnext⟩
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mp hprop, hmin_iff.mpr hmin, hlen_eq.symm ▸ hlen, hnext_iff.mpr hnext⟩

/-- Extracts an irreducible factor `G ∣ g` with `toGeneric G ∈ ZP`, `toGeneric (separant G) ∉ ZP`,
    `InBox (shape G) (shape g)`, and `1 ≤ (shape G).t`, from any `g ∈ ZP` with `separant g ∉ ZP`. -/
theorem exists_irred_factor_reg {g : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hgZ : toGeneric g ∈ ZP) (hsepg : toGeneric (separant g) ∉ ZP) :
    ∃ G H : Row 4, Irreducible G ∧ g = G * H ∧ 1 ≤ (shape G).t ∧
      InBox (shape G) (shape g) ∧ toGeneric G ∈ ZP ∧ toGeneric H ∉ ZP ∧
      toGeneric (separant G) ∉ ZP := by
  have hg0 : g ≠ 0 := fun h0 => hsepg (by rw [h0]; simp [separant, toGeneric])
  let M := UniqueFactorizationMonoid.factors g
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hM_in : toGeneric M.prod ∈ ZP := by
    have h1 : toGeneric M.prod * toGeneric (u : Row 4) ∈ ZP := by
      unfold toGeneric at hgZ ⊢; rw [← map_mul, hu]; exact hgZ
    exact (hZ.mem_or_mem h1).resolve_right fun h =>
      hZ.ne_top (Ideal.eq_top_of_isUnit_mem ZP h (by unfold toGeneric; exact u.isUnit.map _))
  have hex_fac : ∀ L : Multiset (Row 4), toGeneric L.prod ∈ ZP → ∃ G ∈ L, toGeneric G ∈ ZP := by
    intro L; induction L using Multiset.induction with
    | empty =>
      intro h; exfalso
      exact hZ.ne_top (Ideal.eq_top_of_isUnit_mem ZP (by unfold toGeneric at h; simpa using h) isUnit_one)
    | @cons a s ih =>
      intro h; rw [Multiset.prod_cons] at h
      have h' : toGeneric a * toGeneric s.prod ∈ ZP := by unfold toGeneric at h ⊢; rwa [map_mul] at h
      rcases hZ.mem_or_mem h' with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨G, hGs, hGZ⟩ := ih hs; exact ⟨G, Multiset.mem_cons_of_mem hGs, hGZ⟩
  obtain ⟨G, hGM, hGZ⟩ := hex_fac M hM_in
  have hG_irr := UniqueFactorizationMonoid.irreducible_of_factor G hGM
  obtain ⟨H, hGH⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hGM
  have hH0 : H ≠ 0 := fun h0 => hg0 (by rw [hGH, h0, mul_zero])
  have hsep_mul : separant g = separant G * H + G * separant H := by rw [hGH]; exact MvPolynomial.pderiv_mul
  have hsep_not_both : toGeneric (separant G) ∉ ZP ∧ toGeneric H ∉ ZP := by
    constructor
    · intro h1; apply hsepg; rw [hsep_mul]; unfold toGeneric; rw [map_add, map_mul, map_mul]
      exact ZP.add_mem (ZP.mul_mem_right _ h1) (ZP.mul_mem_right _ hGZ)
    · intro h1; apply hsepg; rw [hsep_mul]; unfold toGeneric; rw [map_add, map_mul, map_mul]
      exact ZP.add_mem (ZP.mul_mem_left _ h1) (ZP.mul_mem_right _ hGZ)
  have hGt : 1 ≤ (shape G).t := by
    by_contra h0; push Not at h0
    have hdeg0 : G.degreeOf 3 = 0 := by change G.degreeOf 3 < 1 at h0; omega
    have hs0 : separant G = 0 := pderiv_eq_zero_of_degreeOf_zero hdeg0
    exact hsep_not_both.1 (by rw [hs0]; simp [toGeneric])
  have hGbox : InBox (shape G) (shape g) := by
    have hm := shape4_mul_eq (fun h => hG_irr.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hH0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hGH, shape4_toGen, shape4_toGen, shape4_toGen] at hm
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨G, H, hG_irr, hGH, hGt, hGbox, hGZ, hsep_not_both.2, hsep_not_both.1⟩

/-- Builds `GoodSurface2b hm ZP Γ_Z` from ANY regular-invariant-noncontinued witness `g` in `⟨600, 400, 100⟩`! -/
def goodSurface2b_of_witness_le500 {w : I → K} {Γ Γ_Z : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) {ZP : Ideal GeoJets}
    (hZ_prime : ZP.IsPrime) (hZ_ht : ZP.height = 2)
    (hΓ_sub : Γ_Z ⊆ Γ) (hΓ_on : ∀ γ ∈ Γ_Z, ZP ≤ markIdeal (extend (s γ)))
    (hdesc : (ZP.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = ZP)
    {g : Row 4} (hg_box : InBox (shape g) ⟨600, 400, 100⟩)
    (hg_mem : toGeneric g ∈ ZP) (hg_sep : toGeneric (separant g) ∉ ZP)
    (hg_inv : Invariant g ZP) (hg_noncont : toGeneric (K1_13_6.membershipTest g) ∉ ZP)
    (hg_reg : ∀ γ ∈ Γ_Z, atJet (separant g) (extend (s γ)) ≠ 0)
    (hg_noSimple : ∀ γ ∈ Γ_Z, ∀ C : K1_13_6_3.JetIdeal,
      (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C → Invariant g C → ¬ C ≤ markIdeal (extend (s γ))) :
    GoodSurface2b hm ZP Γ_Z :=
  let hex := exists_irred_factor_reg hZ_prime hg_mem hg_sep
  let G := Classical.choose hex
  let hG1 := Classical.choose_spec hex
  let H := Classical.choose hG1
  let hsp := Classical.choose_spec hG1
  have hG_irr : Irreducible G := hsp.1
  have hGH : g = G * H := hsp.2.1
  have hGt : 1 ≤ (shape G).t := hsp.2.2.1
  have hGsh : InBox (shape G) (shape g) := hsp.2.2.2.1
  have hGZ : toGeneric G ∈ ZP := hsp.2.2.2.2.1
  have hHZ : toGeneric H ∉ ZP := hsp.2.2.2.2.2.1
  have hsepGZ : toGeneric (separant G) ∉ ZP := hsp.2.2.2.2.2.2
  have hGbox : InBox (shape G) ⟨600, 400, 100⟩ :=
    ⟨hGsh.1.trans hg_box.1, hGsh.2.1.trans hg_box.2.1, hGsh.2.2.trans hg_box.2.2⟩
  have hGinv : Invariant G ZP := (invariant_iff_of_mul_not_mem hZ_prime hGH hGZ hHZ).mp hg_inv
  have hGnc : toGeneric (K1_13_6.membershipTest G) ∉ ZP := fun h =>
    hg_noncont ((membershipTest_mem_iff_of_mul_not_mem hZ_prime hGH hGZ hHZ hg_sep hGinv).mpr h)
  have hGreg : ∀ γ ∈ Γ_Z, atJet (separant G) (extend (s γ)) ≠ 0 := fun γ hγ h0 => by
    apply hg_reg γ hγ
    have hsm : separant g = separant G * H + G * separant H := by rw [hGH]; exact MvPolynomial.pderiv_mul
    have hG0 : atJet G (extend (s γ)) = 0 := K1_13_6_1.mem_markIdeal.mp (hΓ_on γ hγ hGZ)
    rw [hsm]; unfold atJet; rw [map_add, map_mul, map_mul]; change atJet (separant G) (extend (s γ)) * _ + atJet G (extend (s γ)) * _ = 0
    rw [h0, hG0, zero_mul, zero_mul, add_zero]
  ⟨hZ_prime, hZ_ht, hΓ_sub, hΓ_on, G, hG_irr, hGt, hGbox, hGZ, hsepGZ, hGinv, hGnc, hGreg, by
    intro γ hγ C hsc hCle
    have hsepGC : toGeneric (separant G) ∉ C := fun h => hGreg γ hγ (K1_13_6_1.mem_markIdeal.mp (hCle h))
    have hsepgC : toGeneric (separant g) ∉ C := fun h => hg_reg γ hγ (K1_13_6_1.mem_markIdeal.mp (hCle h))
    have hsc_g : K1_13_6_3.SimpleCut g ZP C :=
      (simpleCut_transfer_of_invariant hZ_prime hsc.minimal.isPrime (le_sup_left.trans hsc.minimal.le)
        hGZ hsepGC hGinv hg_mem hsepgC).mpr hsc
    have hinv_gC : Invariant g C := simpleCut_invariant_of_desc hZ_prime hdesc hg_sep hg_inv hsc_g
    exact hg_noSimple γ hγ C hsc_g.minimal hinv_gC hCle⟩

private theorem pure_sing_bound_77_assign {w_msg : I → K} {Γ Γ_sing : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sing ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (_hon : ∀ γ ∈ Γ_sing, atJet f (extend (s γ)) = 0)
    (hsep : ∀ γ ∈ Γ_sing, atJet (separant f) (extend (s γ)) = 0)
    {c_cut : BJHCap} (hch_cut : Chamber3 c_cut) (hc_cut_t0 : c_cut.2.2 = 0)
    {l_cut multW : ℕ} (hl_cut : 1 ≤ l_cut) (hmultW : 1 ≤ multW)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f (separant f)).minimalPrimesFinset)
    (Γ_W : Ideal GeoJets → Finset K) (hΓ_W_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ_sing)
    (hSurf_cov : ∀ γ ∈ Γ_sing, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      (multW : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_cut.1 ∧ (shape Q_W).j ≤ c_cut.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) l_cut) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_sing.card ≤ pureSingCost b1 j1 t1 c0 c_cut l_cut multW := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  by_cases hj3t1 : j1 = 3 ∧ t1 = 1
  · have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hsep_sh := shape_separant_le hf_box
    have hsep_j0 : (shape (separant f)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
    have hle := subcase2c_row1_bound hm (separant f) hsep_ne hsep_j0 Γ_sing hsub hsep
    unfold pureSingCost; simp only [hj3t1.1, hj3t1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact hle.trans (by have := hsep_sh.1; dsimp only at this; omega)
  · have hflag : (j1 == 3 && t1 == 1) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let p_s1 : Shape := ⟨max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, max 1 (t1 - 1)⟩
    let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
    let c4_s1 : BJHCap := if 2 ≤ t1 then bjhLiftedCap p_s1 133437 else (4, 4, 1)
    let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
    let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
    have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
    have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
    have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
    have hp_s1 : K1_13_7_1.Chamber p_s1 := ⟨by dsimp only [p_s1]; omega, by dsimp only [p_s1]; omega⟩
    have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
    have hch_s1 : Chamber3 c4_s1 := by
      unfold c4_s1; split_ifs
      · unfold bjhLiftedCap Chamber3; dsimp only
        have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s1.t) / 2)) ((4 + 133437 * (p_s1.j - 2)) / 4)
        exact ⟨by omega, le_max_right _ _⟩
      · exact ⟨by decide, by decide⟩
    have hch_s2 : Chamber3 c4_s2 := by
      unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
      have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
      exact ⟨by omega, le_max_right _ _⟩
    have hch4 : Chamber3 c4_j := ⟨by
      have h1 := hch_s1.1; have h2 := hch_s2.1; dsimp only [c4_j]; omega, by
      have h1 := hch_s1.2; have h2 := hch_s2.2; dsimp only [c4_j]; omega⟩
    have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
    have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
      row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
    have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
      have hs := shape_separant_le hf_box
      exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
    have hproper_sep : ¬ f ∣ separant f := not_dvd_separant_of_irred hf ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hmS : Messages6977 w_msg Γ_sing s := hm.mono hsub
    have hb := bkk_4cut_bvp_5D_gen_sub hmS f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch_cut hch4 hch0 hch_cut
      hc2_coords hf_all hsep_all Surfaces_in hSurf_sub Γ_W hΓ_W_sub hSurf_cov true true true (Nat.mul_pos hmultW hl_cut) hmultW
      (fun W hWin hWhit => by
        obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
        have hWm := hSurf_sub hWin
        have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
        have hc_eq : (c_cut.1, c_cut.2.1, 0) = c_cut := by
          rcases c_cut with ⟨a, b, c⟩; dsimp only at hc_cut_t0 ⊢; rw [hc_cut_t0]
        have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_cut m := by
          have h0 := row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩)
          intro m hm; rw [← hc_eq]; exact h0 m hm
        refine ⟨multW, toGeneric Q_W, hmultW, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hl_cut)
        · by_cases hvan : VanishesTo C4 (toGeneric Q_W) l_cut
          · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hfC4 : toGeneric f ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
            have hsepC4 : toGeneric (separant f) ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl)))
            refine ⟨l_cut, hl_cut, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
            have hC4hit' : ∃ γ ∈ Γ_sing, C4 ≤ markIdeal (extend (s γ)) := by
              obtain ⟨γ, hγ, hle⟩ := hC4hit; exact ⟨γ, hΓ_W_sub W hWin hγ, hle⟩
            rcases sing_prime_dichotomy hmS hf hf_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit' hfC4 hsepC4 with
              ⟨γ₀, _, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
            · obtain ⟨γ_w, hγ_w, hle_w⟩ := hC4hit
              exact Or.inl ⟨rfl, γ_w, hγ_w, fun γ' hγ' hle' =>
                (huniq γ' (hΓ_W_sub W hWin hγ') hle').trans (huniq γ_w (hΓ_W_sub W hWin hγ_w) hle_w).symm⟩
            · have ht1_2 : 2 ≤ t1 := ht2.trans hf_box.2.2
              have hg_box : InBox (shape (separant^[k] f)) p_s1 := by
                have h1 := shape_iter_separant_le hf_box k
                exact ⟨h1.1.trans (by dsimp only [p_s1, pb]; omega), h1.2.1.trans (by dsimp only [p_s1]; omega),
                  h1.2.2.trans (by dsimp only [p_s1]; omega)⟩
              have hbvp_s1 : ∀ x y m, m ∈ (bvpPoly 133442 (separant^[k] f) 133437 x y).support → Allowed3 c4_j m := by
                have hc4_eq : c4_s1 = bjhLiftedCap p_s1 133437 := ite_eq_left ht1_2
                exact fun x y => bvpPoly_allowed3_mono_r hp_s1 (by dsimp only [p_s1]; omega) hg_box (by omega : 133442 ≤ 133437 + 5)
                  (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) x y
              have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] f)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hg_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s1, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s1]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, separant^[k] f, hskC, hsk1_not,
                flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_s1, pb]; omega) (by dsimp only [c2_s, jf, p_s1]; omega),
                hbvp_s1, hsep_s1,
                fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                fun hfalse => absurd hfalse (by decide)⟩
            · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
              by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
              · have hbvp_s2 : ∀ x y m, m ∈ (bvpPoly 133442 (lowerFlow q_C) 133437 x y).support → Allowed3 c4_j m :=
                  fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y
                have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hlf_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                  flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                  hbvp_s2, hsep_s2,
                  fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ _ hC4M =>
                  K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                have h0 := row4_allowed3_of_box hlf_box m hm
                have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                  unfold c4_s2 bjhLiftedCap; dsimp only
                  have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                  have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                    (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                  exact ⟨hB, hJ⟩
                exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · unfold VanishesTo at hvan; push Not at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp
              rw [← hhd]
              have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
                rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩ := by
                refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQb)
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQj)
                · change (hasseDeriv β Q_W).degreeOf 3 ≤ Q_W.degreeOf 3
                  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                  refine Finset.sup_le fun m hm => ?_
                  exact (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
              intro m hm; rw [← hc_eq]; exact row4_allowed3_of_box hbox m hm
            · have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
              have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp
              rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
              apply atJet_eq_zero_of_orderAt_5d (r := l_cut - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
              intro m hm
              have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
                shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
              rw [hcomm] at hm
              have hma : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support := by
                rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hge := hQord γ hγ hWM (m + β) hma
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
              unfold multiOrder; omega)
    unfold pureSingCost bvpTerm; rw [hflag, ite_eq_right (by decide)]
    simp only [↓reduceIte, Koala6978.Jet4.Descent.errors6977, Koala6978.Jet4.Descent.incidenceGap6977] at hb ⊢
    rw [show 13824 * multW * l_cut = 13824 * (multW * l_cut) by ring]
    exact hb

/-! ### Section 3: `sing_keep_good2b_bound_76` (`S_keep_sep` Handler) -/

/-- Bounds ALL marks on `S_sep ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset` that fail
    `GoodSurface2b` by `singKeepGood2bCost b1 j1 t1 addQ230Hi`! -/
theorem sing_keep_good2b_bound_76 {w : I → K} {Γ Γ_sep : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_sep ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 120) (hj_cap : j1 ≤ 45)
    (S_sep : Finset (Ideal GeoJets))
    (hS_sub : S_sep ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset)
    (hcov : ∀ γ ∈ Γ_sep, ∃ W ∈ S_sep, W ≤ markIdeal (extend (s γ)))
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_sep, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (addQ230Hi : Bool) (Q_230 : Row 4)
    (hQ230_box : addQ230Hi = true → InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : addQ230Hi = true → ∀ γ ∈ Γ_sep, atJet Q_230 (extend (s γ)) = 0)
    (hBad_sep : ∀ W ∈ S_sep, (addQ230Hi = true → toGeneric Q_230 ∈ W) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_sep ∧
      (Γ_sep \ Γ_keep).card ≤ singKeepGood2bCost b1 j1 t1 addQ230Hi ∧
      ∀ W ∈ S_sep, ∀ Γ_Z : Finset K, Γ_Z ⊆ Γ_keep → 2 ≤ Γ_Z.card →
        (∀ γ ∈ Γ_Z, W ≤ markIdeal (extend (s γ))) → Nonempty (GoodSurface2b hm W Γ_Z) := by
  classical
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_sep, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hS_sub hWS)).le (Ideal.subset_span (Or.inl rfl))))
  have hsep_on : ∀ γ ∈ Γ_sep, atJet (separant F) (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hS_sub hWS)).le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
  by_cases hj3t1 : j1 = 3 ∧ t1 = 1
  · refine ⟨∅, Finset.empty_subset _, ?_, fun _ _ Γ_Z hZ h2 _ => by
      have h0 : Γ_Z = ∅ := Finset.subset_empty.mp hZ; rw [h0] at h2; simp at h2⟩
    rw [Finset.sdiff_empty]
    have hr1 := row1_pad_bound_77 hm hsub hF_box ht1 hj_lt hj3t1 hsep_on
    unfold singKeepGood2bCost; dsimp only; omega
  · let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    have hS_ht : ∀ W ∈ S_sep, W.height = 2 := fun W hW => by
      have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_sub hW)
      have hrel : IsRelPrime (toGeneric F) (toGeneric (separant F)) := by
        apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
          (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
        intro r hrf hrs hr
        obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
        have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
          apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
        rcases hF.dvd_iff.mp (had hrf) with hu | hass
        · exact ha.not_isUnit hu
        · exact hproper_sep (hass.dvd.trans (had hrs))
      exact K1_13_6_1_2.pair_height (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel hWm
    -- 1. Peel `Q_230 ∉ W` when `addQ230Hi = true`!
    let Γ_q230 := if addQ230Hi then Γ_sep.filter fun γ => ∃ W ∈ S_sep, toGeneric Q_230 ∉ W ∧ W ≤ markIdeal (extend (s γ)) else ∅
    have hq230_card : Γ_q230.card ≤ if addQ230Hi then pureSingCost b1 j1 t1 c0 (308, 129, 0) 1 1 else 0 := by
      dsimp only [Γ_q230]; split_ifs with ha
      · let S_nq := S_sep.filter fun W => toGeneric Q_230 ∉ W
        exact pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt hb1 hj3 ht1_ge h3t
          (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
          (fun γ hγ => hsep_on γ (Finset.mem_filter.mp hγ).1)
          ⟨by decide, by decide⟩ rfl (l_cut := 1) (multW := 1) le_rfl le_rfl
          S_nq ((Finset.filter_subset _ _).trans hS_sub)
          (fun γ hγ => by
            obtain ⟨W, hWS, hnq, hWle⟩ := (Finset.mem_filter.mp hγ).2
            exact ⟨W, Finset.mem_filter.mpr ⟨hWS, hnq⟩, hWle⟩)
          (fun W hWin _ => by
            have hWf := Finset.mem_filter.mp hWin
            have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_sub hWf.1)
            exact ⟨((cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
              Q_230, (hQ230_box ha).1, (hQ230_box ha).2.1, hWf.2,
              fun γ hγ _ => orderAt_one_of_atJet_zero (hQ230_on ha γ (Finset.mem_filter.mp hγ).1)⟩)
      · simp
    let Γ' := Γ_sep \ Γ_q230
    have hΓ'_sub : Γ' ⊆ Γ := Finset.sdiff_subset.trans hsub
    -- 2. Partition remaining surfaces in `S_sep`: `uniq` (≤ 1 mark), `cyl`, and `noncyl` (`kOf W`)!
    let IsNonCyl (W : Ideal GeoJets) : Prop :=
      ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ W ∧ toGeneric (separant (separant^[k] F)) ∉ W
    let kOf (W : Ideal GeoJets) : ℕ := if h : IsNonCyl W then Classical.choose h else 1
    let Γ_uniq := Γ'.filter fun γ =>
      ∃ W ∈ S_sep, W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ', W ≤ markIdeal (extend (s γ')) → γ' = γ
    let Γ_cyl := Γ'.filter fun γ =>
      ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) ∧ ∀ m, toGeneric (liftLower (coeff3 F m)) ∈ W
    let Γ_zsep := Γ'.filter fun γ =>
      ∃ W ∈ S_sep, IsNonCyl W ∧ W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0
    let Γ_nik := Γ'.filter fun γ =>
      ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ atJet (separant^[k] F) (extend (s γ)) = 0 ∧
        atJet (separant (separant^[k] F)) (extend (s γ)) ≠ 0 ∧
        ∃ W ∈ (intersectionIdeal (separant^[k] F) F).minimalPrimesFinset,
          W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] F) W
    let Γ_cs := Γ'.filter fun γ =>
      ∃ W ∈ S_sep, IsNonCyl W ∧ (addQ230Hi = true → toGeneric Q_230 ∈ W) ∧
        Invariant (separant^[kOf W] F) W ∧ W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 ∧
        (toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∈ W ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W ∧
            (divisorIdeal W (K1_13_6.membershipTest (separant^[kOf W] F))).IsMinimalPrime C ∧
            Invariant (separant^[kOf W] F) C ∧ C ≤ markIdeal (extend (s γ)))
    let Γ_keep := Γ' \ (Γ_uniq ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cs)
    -- Bound each of the 5 sets!
    have huniq_card : Γ_uniq.card ≤ bf * bf := by
      let fW : K → Ideal GeoJets := fun γ =>
        if h : ∃ W ∈ S_sep, W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ', W ≤ markIdeal (extend (s γ')) → γ' = γ
        then Classical.choose h else ⊥
      have hinj : Set.InjOn fW (Γ_uniq : Set K) := fun γ₁ h₁ γ₂ h₂ heq => by
        have h1 := (Finset.mem_filter.mp h₁).2; have h2 := (Finset.mem_filter.mp h₂).2
        have hs1 := Classical.choose_spec h1; have hs2 := Classical.choose_spec h2
        have hW : Classical.choose h1 = Classical.choose h2 := by
          dsimp only [fW] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq; exact heq
        exact hs2.2.2 γ₁ (Finset.mem_filter.mp h₁).1 (hW ▸ hs1.2.1)
      have himg : Γ_uniq.image fW ⊆ S_sep := fun W hW => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hW
        have h1 := (Finset.mem_filter.mp hγ).2
        dsimp only [fW]; rw [dite_eq_left h1]; exact (Classical.choose_spec h1).1
      have hScard : S_sep.card ≤ bf * bf := by
        have hcb := cutCycle_bounds_77 hF ht1 hproper_sep
        have hsum1 : ((intersectionIdeal F (separant F)).minimalPrimesFinset.card : ℚ) ≤
            ∑ P ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
              (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) P : ℚ) * MvPolynomial.affineDegree P := by
          rw [show ((intersectionIdeal F (separant F)).minimalPrimesFinset.card : ℚ) =
            ∑ _P ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset, (1 : ℚ) by simp]
          refine Finset.sum_le_sum fun P hP => ?_
          have hPm := Ideal.mem_minimalPrimesFinset.mp hP
          have hspec := hcb.1 P hPm
          have hdeg1 : (1 : ℚ) ≤ MvPolynomial.affineDegree P := K1_13_6_3_6.degree_at_least_one P hPm.isPrime.ne_top hspec.1
          have hcw1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) P := by
            have hlt : cycleLength (intersectionIdeal F (separant F)) P hPm.isPrime < ⊤ :=
              lt_of_le_of_lt hspec.2.2 (ENat.natCast_lt_top _)
            have hen : (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) P : ℕ∞) =
                cycleLength (intersectionIdeal F (separant F)) P hPm.isPrime := by
              simp only [K1_13_6_3.cycleWeight, dite_eq_left hPm.isPrime]; exact ENat.natCast_toNat (ne_top_of_lt hlt)
            exact_mod_cast (hen ▸ hspec.2.1 : (1 : ℕ∞) ≤ _)
          simpa using mul_le_mul (by exact_mod_cast hcw1 : (1 : ℚ) ≤ _) hdeg1 zero_le_one (by positivity)
        have hAll : (intersectionIdeal F (separant F)).minimalPrimesFinset.card ≤ (shape F).b * (shape (separant F)).b := by
          exact_mod_cast hsum1.trans hcb.2
        have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
        have hsb : (shape (separant F)).b ≤ bf := (shape_separant_le hF_box).1.trans (by dsimp only [bf, pb]; omega)
        exact (Finset.card_le_card hS_sub).trans (hAll.trans (Nat.mul_le_mul hFb hsb))
      rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card himg).trans hScard
    have hcyl_card : Γ_cyl.card ≤ bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824 :=
      cyl_not_bound_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1 hj_lt hb1 hj3 ht1_ge h3t hj3t1
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hzsep_card : Γ_zsep.card ≤ pureSingCost b1 j1 t1 c0 c0_sep 1 1 := by
      let S_z := S_sep.filter fun W => IsNonCyl W
      let Γ_Wz (W : Ideal GeoJets) : Finset K := Γ_zsep.filter fun γ => atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0
      exact pure_sing_bound_77_assign hm ((Finset.filter_subset _ _).trans hΓ'_sub)
        hF hF_box ht1 hj_lt hb1 hj3 ht1_ge h3t
        (fun γ hγ => hF_on γ (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
        (fun γ hγ => hsep_on γ (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
        ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩ rfl (l_cut := 1) (multW := 1) le_rfl le_rfl
        S_z ((Finset.filter_subset _ _).trans hS_sub) Γ_Wz (fun _ _ => Finset.filter_subset _ _)
        (fun γ hγ => by
          obtain ⟨W, hWS, hnc, hWle, h0⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨W, Finset.mem_filter.mpr ⟨hWS, hnc⟩, Finset.mem_filter.mpr ⟨hγ, h0⟩, hWle⟩)
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_sub hWf.1)
          have hnc : IsNonCyl W := hWf.2
          have hk_spec := Classical.choose_spec hnc
          have hkeq : kOf W = Classical.choose hnc := dite_eq_left hnc
          have hs := shape_separant_le (shape_iter_separant_le hF_box (kOf W))
          exact ⟨((cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
            separant (separant^[kOf W] F),
            by have := hs.1; dsimp only [c0_sep, pb] at this ⊢; omega,
            by have := hs.2.1; dsimp only [c0_sep] at this ⊢; omega,
            hkeq ▸ hk_spec.2.2.2, fun γ hγ _ => orderAt_one_of_atJet_zero (Finset.mem_filter.mp hγ).2⟩)
    have hnik_card : Γ_nik.card ≤ singNiKCost b1 j1 t1 c0 := by
      have hprod : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p := by
        have h1 : max b1 j1 ≤ 120 := by omega
        have h2 : max (max b1 j1) (max (j1 + 1) 5) ≤ 120 := by omega
        exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
      exact sing_ni_k_bound_77_cov hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box h3t ht1 ht_lt hprod
        (fun γ hγ => hF_on γ (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hcs_card : Γ_cs.card ≤ 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) := by
      have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
      have hsb : (shape (separant F)).b ≤ bf := (shape_separant_le hF_box).1.trans (by dsimp only [bf, pb]; omega)
      exact continued_marks_sing_bound_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) BadPairs hBad
        (fun γ hγ => hnot_g2 γ (Finset.sdiff_subset (Finset.mem_filter.mp hγ).1))
        F (separant F) hF ht1 hproper_sep hFb hsb
        (fun W => separant^[kOf W] F)
        (fun W _ => (shape_iter_separant_le hF_box (kOf W)).1.trans (by dsimp only [bf, pb]; omega))
        (fun γ hγ => by
          obtain ⟨W, hWS, hnc, hq, hinv, hWle, hsepne, hcont⟩ := (Finset.mem_filter.mp hγ).2
          have hk_spec := Classical.choose_spec hnc
          have hkeq : kOf W = Classical.choose hnc := dite_eq_left hnc
          exact ⟨W, Ideal.mem_minimalPrimesFinset.mp (hS_sub hWS), hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2,
            hinv, hWle, hsepne, hBad_sep W hWS hq _ (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv, hcont⟩)
    refine ⟨Γ_keep, Finset.sdiff_subset.trans Finset.sdiff_subset, ?_, ?_⟩
    · have hcov_b : Γ_sep \ Γ_keep ⊆ Γ_q230 ∪ (Γ_uniq ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cs) := fun γ hγ => by
        have h := Finset.mem_sdiff.mp hγ
        by_cases hq : γ ∈ Γ_q230
        · exact Finset.mem_union_left _ hq
        · exact Finset.mem_union_right _ (by
            by_contra hn; exact h.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h.1, hq⟩, hn⟩))
      have h1 := (Finset.card_le_card hcov_b).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (Γ_uniq ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik) Γ_cs
      have h3 := Finset.card_union_le (Γ_uniq ∪ Γ_cyl ∪ Γ_zsep) Γ_nik
      have h4 := Finset.card_union_le (Γ_uniq ∪ Γ_cyl) Γ_zsep
      have h5 := Finset.card_union_le Γ_uniq Γ_cyl
      have htot : (Γ_sep \ Γ_keep).card ≤ Γ_q230.card + (Γ_uniq.card + Γ_cyl.card + Γ_zsep.card + Γ_nik.card + Γ_cs.card) := by omega
      unfold singKeepGood2bCost; dsimp only
      have hsum : Γ_q230.card + (Γ_uniq.card + Γ_cyl.card + Γ_zsep.card + Γ_nik.card + Γ_cs.card) ≤
          (if addQ230Hi then pureSingCost b1 j1 t1 c0 (308, 129, 0) 1 1 else 0) +
          (bf * bf + (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
            pureSingCost b1 j1 t1 c0 c0_sep 1 1 + singNiKCost b1 j1 t1 c0 +
            (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf))) :=
        Nat.add_le_add hq230_card (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          huniq_card hcyl_card) hzsep_card) hnik_card) hcs_card)
      refine htot.trans (hsum.trans ?_)
      have hreorder :
          (if addQ230Hi then pureSingCost b1 j1 t1 c0 (308, 129, 0) 1 1 else 0) +
          (bf * bf + (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
            pureSingCost b1 j1 t1 c0 c0_sep 1 1 + singNiKCost b1 j1 t1 c0 +
            (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf))) =
          (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
          pureSingCost b1 j1 t1 c0 c0_sep 1 1 +
          (if addQ230Hi then pureSingCost b1 j1 t1 c0 (308, 129, 0) 1 1 else 0) +
          singNiKCost b1 j1 t1 c0 +
          (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) + bf * bf) := by ring
      rw [hreorder]; exact Nat.add_le_add_left (Nat.le_add_right _ b1) _
    · intro W hWS Γ_Z hZsub hZ2 hZon
      obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < Γ_Z.card)
      have hγ₀_d := Finset.mem_sdiff.mp (hZsub hγ₀)
      have hγ₀' := hγ₀_d.1
      have hWle₀ := hZon γ₀ hγ₀
      have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_sub hWS)
      have hFW : toGeneric F ∈ W := hWm.le (Ideal.subset_span (Or.inl rfl))
      have hsepW : toGeneric (separant F) ∈ W := hWm.le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
      have hnot_u0 : γ₀ ∉ Γ_uniq := fun h => hγ₀_d.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
      have hnot_cyl0 : γ₀ ∉ Γ_cyl := fun h => hγ₀_d.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have hnot_zs0 : γ₀ ∉ Γ_zsep := fun h => hγ₀_d.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnot_nik0 : γ₀ ∉ Γ_nik := fun h => hγ₀_d.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnot_cs0 : γ₀ ∉ Γ_cs := fun h => hγ₀_d.2 (Finset.mem_union_right _ h)
      rcases sing_prime_dichotomy (hm.mono hΓ'_sub) hF hF_box ht1 ht_lt hj_lt hj3t1 W hWm.isPrime ⟨γ₀, hγ₀', hWle₀⟩ hFW hsepW with
        ⟨γu, _, hu⟩ | ⟨_, k, hk1, hk2, hskW, hsk1W⟩ | ⟨hcylW, _⟩
      · exfalso; have hγeq : γ₀ = γu := hu γ₀ hγ₀' hWle₀
        exact hnot_u0 (Finset.mem_filter.mpr ⟨hγ₀', W, hWS, hWle₀, fun γ' hγ'' hle => (hu γ' hγ'' hle).trans hγeq.symm⟩)
      · have hnc : IsNonCyl W := ⟨k, hk1, hk2, hskW, hsk1W⟩
        have hk_spec := Classical.choose_spec hnc
        have hkeq : kOf W = Classical.choose hnc := dite_eq_left hnc
        have hsep_ne0 : atJet (separant (separant^[kOf W] F)) (extend (s γ₀)) ≠ 0 := fun h0 =>
          hnot_zs0 (Finset.mem_filter.mpr ⟨hγ₀', W, hWS, hnc, hWle₀, h0⟩)
        have hinv : Invariant (separant^[kOf W] F) W := by
          by_contra hni
          have hndvd_k : ¬ F ∣ separant^[kOf W] F :=
            not_dvd_iter_separant_of_irred hF (hkeq ▸ hk_spec.1) (hkeq ▸ hk_spec.2.1) (lt_of_le_of_lt hF_box.2.2 ht_lt)
          have hcomm : intersectionIdeal (separant^[kOf W] F) F = intersectionIdeal F (separant^[kOf W] F) := by
            unfold intersectionIdeal; congr 1; exact Set.pair_comm _ _
          have hWm_k : (intersectionIdeal (separant^[kOf W] F) F).IsMinimalPrime W := by
            rw [hcomm]; exact isMinimalPrime_intersection_of_height_two hF hndvd_k hWm.isPrime (hS_ht W hWS) hFW (hkeq ▸ hk_spec.2.2.1)
          exact hnot_nik0 (Finset.mem_filter.mpr ⟨hγ₀', kOf W, hkeq ▸ hk_spec.1, hkeq ▸ hk_spec.2.1,
            K1_13_6_1.mem_markIdeal.mp (hWle₀ (hkeq ▸ hk_spec.2.2.1)), hsep_ne0, W, Ideal.mem_minimalPrimesFinset.mpr hWm_k, hWle₀, hni⟩)
        have hq : addQ230Hi = true → toGeneric Q_230 ∈ W := fun ha => by
          by_contra hnq
          exact (Finset.mem_sdiff.mp hγ₀').2 (by dsimp only [Γ_q230]; rw [ite_eq_left ha]; exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ₀').1, W, hWS, hnq, hWle₀⟩)
        have hmt : toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W := fun hmem =>
          hnot_cs0 (Finset.mem_filter.mpr ⟨hγ₀', W, hWS, hnc, hq, hinv, hWle₀, hsep_ne0, Or.inl hmem⟩)
        have hsh_g : InBox (shape (separant^[kOf W] F)) ⟨b1, j1, t1⟩ := by
          have hs := shape_iter_separant_le hF_box (kOf W)
          exact ⟨hs.1.trans (Nat.sub_le _ _), hs.2.1.trans (Nat.sub_le _ _), hs.2.2.trans (Nat.sub_le _ _)⟩
        have hZsub_Γ : Γ_Z ⊆ Γ := hZsub.trans (Finset.sdiff_subset.trans hΓ'_sub)
        exact ⟨goodSurface2b_of_witness_le500 hm hWm.isPrime (hS_ht W hWS) hZsub_Γ hZon
          (desc_of_minPrime_pair hF ht1 hproper_sep (by
            have h1 : (shape F).b ≤ 120 := hF_box.1.trans hb_cap
            have h2 : (shape (separant F)).b ≤ 120 := (shape_separant_le hF_box).1.trans ((Nat.sub_le _ _).trans hb_cap)
            exact (Nat.mul_le_mul h1 h2).trans_lt (by decide)) hWm)
          (g := separant^[kOf W] F) ⟨hsh_g.1.trans (by dsimp only; omega), hsh_g.2.1.trans (by dsimp only; omega), hsh_g.2.2.trans (by dsimp only; omega)⟩
          (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv hmt
          (fun γ hγ h0 => by
            have hγd := Finset.mem_sdiff.mp (hZsub hγ)
            exact hγd.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hγd.1, W, hWS, hnc, hZon γ hγ, h0⟩)))))
          (fun γ hγ C hCmin hCinv hCle => by
            have hγd := Finset.mem_sdiff.mp (hZsub hγ)
            have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
              hγd.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hγd.1, W, hWS, hnc, hZon γ hγ, h0⟩))))
            exact hγd.2 (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hγd.1, W, hWS, hnc, hq, hinv, hZon γ hγ, hsep_ne,
                Or.inr ⟨C, hmt, hCmin, hCinv, hCle⟩⟩)))⟩
      · exfalso; exact hnot_cyl0 (Finset.mem_filter.mpr ⟨hγ₀', W, hS_sub hWS, hWle₀, hcylW⟩)

end
end Koala6978.Jet4.Subcase2bGood2b

end
