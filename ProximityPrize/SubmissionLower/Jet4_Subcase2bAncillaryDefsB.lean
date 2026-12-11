import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsA

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# `G_230 \ Pers24B` Tile Certificates — Part A (`Jet4_Subcase2bAncillaryDefsB`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Descent (pr714LayerNeed77)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)

structure G230NpTile where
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

def checkNpTile (T : G230NpTile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  let ok1 :=
    decide (1 ≤ T.r1l ∧ T.r1l ≤ 500) &&
    (if T.r1m == 0 then decide (T.r1l = 1)
     else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l) &&
    decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r1l (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 157000000000 * w0)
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
    (decide (T.r3l ≤ 31) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r3l) &&
    (if T.r3m == 1 then
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)
     else
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 true ≤ 1273000000000 * w0))
  ok1 && ok2 && ok3

def g230NpTilesA : List G230NpTile := [
  ⟨30, 38, 4, 6, 1, 2, 0, 1, 1, 61, 1, 31⟩,
  ⟨24, 28, 7, 8, 1, 2, 0, 1, 1, 61, 1, 31⟩,
  ⟨19, 28, 9, 9, 1, 3, 0, 1, 1, 61, 1, 31⟩,
  ⟨29, 33, 7, 8, 1, 2, 0, 1, 1, 61, 1, 31⟩,
  ⟨34, 38, 7, 8, 1, 2, 0, 1, 0, 9, 1, 31⟩,
  ⟨29, 33, 9, 9, 1, 3, 0, 1, 0, 10, 1, 31⟩,
  ⟨34, 38, 9, 9, 1, 3, 0, 1, 0, 12, 1, 37⟩,
  ⟨39, 48, 3, 4, 1, 1, 0, 1, 0, 6, 1, 31⟩,
  ⟨39, 48, 5, 6, 1, 2, 0, 1, 0, 9, 1, 31⟩,
  ⟨49, 57, 3, 4, 1, 1, 0, 1, 0, 12, 1, 40⟩,
  ⟨49, 57, 5, 6, 1, 2, 0, 1, 0, 14, 1, 45⟩,
  ⟨39, 43, 7, 7, 1, 2, 0, 1, 0, 12, 1, 37⟩,
  ⟨39, 43, 8, 8, 1, 2, 0, 1, 0, 13, 1, 40⟩,
  ⟨44, 48, 7, 8, 1, 2, 1, 14, 0, 14, 1, 44⟩,
  ⟨39, 48, 9, 9, 1, 3, 1, 14, 0, 14, 1, 43⟩,
  ⟨49, 57, 7, 8, 1, 2, 1, 16, 0, 16, 1, 50⟩,
  ⟨49, 57, 9, 9, 1, 3, 1, 18, 0, 18, 1, 54⟩,
  ⟨4, 10, 11, 11, 1, 3, 0, 1, 1, 61, 1, 31⟩,
  ⟨11, 17, 10, 11, 1, 3, 0, 1, 1, 61, 1, 31⟩,
  ⟨4, 10, 12, 12, 1, 4, 0, 1, 1, 61, 1, 31⟩,
  ⟨5, 10, 13, 13, 1, 4, 0, 1, 0, 10, 1, 31⟩,
  ⟨11, 17, 12, 12, 1, 4, 0, 1, 0, 10, 1, 31⟩,
  ⟨11, 17, 13, 13, 1, 4, 0, 1, 0, 12, 1, 34⟩,
  ⟨18, 24, 10, 10, 1, 3, 0, 1, 1, 61, 1, 31⟩,
  ⟨18, 21, 11, 11, 1, 3, 0, 1, 0, 9, 1, 31⟩,
  ⟨22, 24, 11, 11, 1, 3, 0, 1, 0, 11, 1, 32⟩,
  ⟨25, 30, 10, 10, 1, 3, 0, 1, 0, 10, 1, 31⟩,
  ⟨25, 27, 11, 11, 1, 3, 0, 1, 0, 12, 1, 35⟩,
  ⟨28, 30, 11, 11, 1, 3, 1, 13, 0, 13, 1, 39⟩,
  ⟨18, 21, 12, 12, 1, 4, 0, 1, 0, 12, 1, 34⟩,
  ⟨22, 24, 12, 12, 1, 4, 1, 13, 0, 13, 1, 38⟩,
  ⟨18, 24, 13, 13, 1, 4, 1, 14, 0, 14, 1, 40⟩,
  ⟨25, 30, 12, 12, 1, 4, 1, 14, 0, 14, 1, 40⟩,
  ⟨25, 30, 13, 13, 1, 4, 1, 16, 0, 16, 1, 45⟩,
  ⟨5, 11, 14, 14, 1, 4, 1, 13, 0, 13, 1, 36⟩,
  ⟨5, 11, 15, 15, 1, 5, 1, 15, 0, 15, 1, 42⟩,
  ⟨6, 11, 16, 16, 1, 5, 1, 16, 0, 16, 1, 47⟩,
  ⟨12, 17, 14, 14, 1, 4, 1, 14, 0, 14, 1, 41⟩,
  ⟨12, 17, 15, 15, 1, 5, 1, 16, 0, 16, 1, 46⟩,
  ⟨12, 17, 16, 16, 1, 5, 1, 17, 0, 17, 1, 50⟩,
  ⟨18, 24, 14, 14, 1, 4, 1, 15, 0, 15, 1, 45⟩,
  ⟨18, 24, 15, 15, 1, 5, 1, 17, 0, 17, 1, 49⟩,
  ⟨18, 24, 16, 16, 1, 5, 1, 19, 0, 19, 1, 53⟩,
  ⟨25, 30, 14, 15, 1, 5, 1, 17, 0, 17, 1, 49⟩,
  ⟨25, 30, 16, 16, 1, 5, 1, 20, 0, 20, 1, 56⟩,
  ⟨31, 32, 10, 10, 1, 3, 0, 1, 0, 12, 1, 37⟩,
  ⟨33, 34, 10, 10, 1, 3, 0, 1, 0, 13, 1, 40⟩,
  ⟨35, 37, 10, 10, 1, 3, 1, 14, 0, 14, 1, 42⟩,
  ⟨31, 34, 11, 11, 1, 3, 1, 14, 0, 14, 1, 42⟩,
  ⟨35, 37, 11, 11, 1, 3, 1, 15, 0, 15, 1, 46⟩,
  ⟨38, 44, 10, 10, 1, 3, 1, 15, 0, 15, 1, 46⟩,
  ⟨38, 44, 11, 11, 1, 3, 1, 17, 0, 17, 1, 49⟩,
  ⟨31, 37, 12, 12, 1, 4, 1, 16, 0, 16, 1, 46⟩,
  ⟨31, 37, 13, 13, 1, 4, 1, 17, 0, 17, 1, 50⟩,
  ⟨38, 44, 12, 13, 1, 4, 1, 18, 0, 18, 1, 52⟩,
  ⟨45, 51, 10, 11, 1, 3, 1, 18, 0, 18, 1, 53⟩,
  ⟨52, 57, 10, 11, 1, 3, 1, 20, 0, 20, 1, 59⟩,
  ⟨45, 51, 12, 13, 1, 4, 1, 20, 0, 20, 1, 58⟩,
  ⟨52, 57, 12, 13, 1, 4, 1, 22, 0, 22, 1, 63⟩,
  ⟨31, 37, 14, 14, 1, 4, 1, 18, 0, 18, 1, 53⟩,
  ⟨31, 37, 15, 15, 1, 5, 1, 20, 0, 20, 1, 56⟩,
  ⟨31, 37, 16, 16, 1, 5, 1, 21, 0, 21, 1, 59⟩,
  ⟨38, 44, 14, 15, 1, 5, 1, 20, 0, 20, 1, 58⟩,
  ⟨38, 44, 16, 16, 1, 5, 1, 22, 0, 22, 1, 63⟩,
  ⟨45, 51, 14, 15, 1, 5, 1, 22, 0, 22, 1, 62⟩,
  ⟨45, 51, 16, 16, 1, 5, 1, 23, 0, 23, 1, 67⟩,
  ⟨52, 57, 14, 15, 1, 5, 1, 23, 0, 23, 1, 67⟩,
  ⟨52, 57, 16, 16, 1, 5, 1, 24, 0, 24, 1, 70⟩,
  ⟨58, 84, 3, 6, 1, 2, 1, 17, 0, 17, 1, 52⟩,
  ⟨58, 71, 7, 9, 1, 3, 1, 20, 0, 20, 1, 59⟩,
  ⟨72, 84, 7, 9, 1, 3, 1, 23, 0, 23, 1, 69⟩,
  ⟨85, 110, 3, 6, 1, 2, 1, 25, 0, 25, 1, 72⟩,
  ⟨85, 104, 7, 9, 1, 3, 1, 26, 0, 26, 1, 76⟩,
  ⟨58, 67, 10, 11, 1, 3, 1, 22, 0, 22, 1, 64⟩,
  ⟨58, 67, 12, 13, 1, 4, 1, 23, 0, 23, 1, 67⟩
]

private theorem g230NpTilesA_ok_0 : ((g230NpTilesA.drop 0).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_1 : ((g230NpTilesA.drop 6).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_2 : ((g230NpTilesA.drop 12).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_3 : ((g230NpTilesA.drop 18).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_4 : ((g230NpTilesA.drop 24).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_5 : ((g230NpTilesA.drop 30).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_6 : ((g230NpTilesA.drop 36).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_7 : ((g230NpTilesA.drop 42).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_8 : ((g230NpTilesA.drop 48).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_9 : ((g230NpTilesA.drop 54).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_10 : ((g230NpTilesA.drop 60).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_11 : ((g230NpTilesA.drop 66).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesA_ok_12 : ((g230NpTilesA.drop 72).take 3).all checkNpTile = true := by decide +kernel
theorem g230NpTilesA_all_ok : g230NpTilesA.all checkNpTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : g230NpTilesA.length = 75 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 6
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 0).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_0 _ hm
  by_cases h1 : i < 12
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 6).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 6, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_1 _ hm
  by_cases h2 : i < 18
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 12).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 12, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_2 _ hm
  by_cases h3 : i < 24
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 18).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 18, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_3 _ hm
  by_cases h4 : i < 30
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 24).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_4 _ hm
  by_cases h5 : i < 36
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 30).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 30, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_5 _ hm
  by_cases h6 : i < 42
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 36).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 36, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_6 _ hm
  by_cases h7 : i < 48
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 42).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 42, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_7 _ hm
  by_cases h8 : i < 54
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 48).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 48, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_8 _ hm
  by_cases h9 : i < 60
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 54).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 54, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_9 _ hm
  by_cases h10 : i < 66
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 60).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 60, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_10 _ hm
  by_cases h11 : i < 72
  · have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 66).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 66, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesA_ok_11 _ hm
  have hm : g230NpTilesA[i] ∈ (g230NpTilesA.drop 72).take 3 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 72, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp g230NpTilesA_ok_12 _ hm

end Koala6978.Jet4.Subcase2bAncillaryDefs
