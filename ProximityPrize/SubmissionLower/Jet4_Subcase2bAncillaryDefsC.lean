import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsA

section Merged_Jet4_Subcase2bAncillaryDefsB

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

end Merged_Jet4_Subcase2bAncillaryDefsB


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# `G_230 \ Pers24B` Tile Certificates — Part B + Cover (`Jet4_Subcase2bAncillaryDefsC`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)

def g230NpTilesB : List G230NpTile := [
  ⟨68, 77, 10, 11, 1, 3, 1, 24, 0, 24, 1, 70⟩,
  ⟨68, 77, 12, 13, 1, 4, 1, 25, 0, 25, 1, 72⟩,
  ⟨58, 67, 14, 15, 1, 5, 1, 24, 0, 24, 1, 70⟩,
  ⟨58, 67, 16, 16, 1, 5, 1, 25, 0, 25, 1, 73⟩,
  ⟨68, 77, 14, 15, 1, 5, 1, 26, 0, 26, 1, 75⟩,
  ⟨68, 77, 16, 16, 1, 5, 1, 27, 0, 27, 1, 77⟩,
  ⟨78, 87, 10, 13, 1, 4, 1, 26, 0, 26, 1, 75⟩,
  ⟨88, 97, 10, 13, 1, 4, 1, 27, 0, 27, 1, 79⟩,
  ⟨78, 89, 14, 15, 1, 5, 1, 27, 0, 27, 1, 79⟩,
  ⟨78, 84, 16, 16, 1, 5, 1, 28, 0, 28, 1, 81⟩,
  ⟨6, 15, 17, 18, 1, 6, 1, 18, 0, 18, 1, 51⟩,
  ⟨7, 15, 19, 20, 1, 6, 1, 21, 0, 21, 1, 59⟩,
  ⟨16, 25, 17, 18, 1, 6, 1, 19, 0, 19, 1, 56⟩,
  ⟨16, 25, 19, 20, 1, 6, 1, 22, 0, 22, 1, 62⟩,
  ⟨7, 16, 21, 22, 1, 7, 1, 23, 0, 23, 1, 64⟩,
  ⟨8, 16, 23, 23, 1, 7, 1, 25, 0, 25, 1, 69⟩,
  ⟨17, 25, 21, 23, 1, 7, 1, 24, 0, 24, 1, 67⟩,
  ⟨26, 35, 17, 18, 1, 6, 1, 21, 0, 21, 1, 60⟩,
  ⟨26, 35, 19, 20, 1, 6, 1, 23, 0, 23, 1, 65⟩,
  ⟨36, 44, 17, 18, 1, 6, 1, 23, 0, 23, 1, 64⟩,
  ⟨36, 44, 19, 20, 1, 6, 1, 24, 0, 24, 1, 69⟩,
  ⟨26, 35, 21, 22, 1, 7, 1, 25, 0, 25, 1, 70⟩,
  ⟨26, 35, 23, 23, 1, 7, 1, 26, 0, 26, 1, 74⟩,
  ⟨36, 44, 21, 22, 1, 7, 1, 26, 0, 26, 1, 73⟩,
  ⟨36, 44, 23, 23, 1, 7, 1, 27, 0, 27, 1, 76⟩,
  ⟨8, 17, 24, 25, 1, 8, 1, 25, 0, 25, 1, 71⟩,
  ⟨9, 17, 26, 27, 1, 9, 1, 27, 0, 27, 1, 75⟩,
  ⟨18, 26, 24, 25, 1, 8, 1, 26, 0, 26, 1, 74⟩,
  ⟨18, 26, 26, 27, 1, 9, 1, 27, 0, 27, 1, 77⟩,
  ⟨10, 14, 28, 28, 1, 9, 1, 28, 0, 28, 1, 79⟩,
  ⟨10, 14, 29, 29, 1, 9, 1, 28, 0, 28, 1, 80⟩,
  ⟨15, 18, 28, 28, 1, 9, 1, 28, 0, 28, 1, 79⟩,
  ⟨15, 18, 29, 29, 1, 9, 1, 29, 0, 29, 1, 81⟩,
  ⟨10, 15, 30, 30, 1, 10, 1, 29, 0, 29, 1, 81⟩,
  ⟨19, 26, 28, 29, 1, 9, 1, 28, 0, 28, 1, 80⟩,
  ⟨27, 35, 24, 25, 1, 8, 1, 27, 0, 27, 1, 76⟩,
  ⟨27, 35, 26, 26, 1, 8, 1, 28, 0, 28, 1, 79⟩,
  ⟨36, 40, 24, 25, 1, 8, 1, 27, 0, 27, 1, 78⟩,
  ⟨41, 44, 24, 25, 1, 8, 1, 28, 0, 28, 1, 79⟩,
  ⟨36, 44, 26, 26, 1, 8, 1, 28, 0, 28, 1, 80⟩,
  ⟨27, 33, 27, 28, 1, 9, 1, 28, 0, 28, 1, 80⟩,
  ⟨34, 40, 27, 27, 1, 9, 1, 29, 0, 29, 1, 81⟩,
  ⟨45, 49, 17, 18, 1, 6, 1, 24, 0, 24, 1, 68⟩,
  ⟨50, 54, 17, 18, 1, 6, 1, 25, 0, 25, 1, 71⟩,
  ⟨45, 54, 19, 19, 1, 6, 1, 25, 0, 25, 1, 72⟩,
  ⟨55, 59, 17, 18, 1, 6, 1, 25, 0, 25, 1, 73⟩,
  ⟨60, 63, 17, 18, 1, 6, 1, 26, 0, 26, 1, 75⟩,
  ⟨55, 63, 19, 19, 1, 6, 1, 26, 0, 26, 1, 76⟩,
  ⟨45, 49, 20, 21, 1, 7, 1, 26, 0, 26, 1, 74⟩,
  ⟨50, 54, 20, 20, 1, 6, 1, 26, 0, 26, 1, 75⟩,
  ⟨50, 54, 21, 21, 1, 7, 1, 27, 0, 27, 1, 77⟩,
  ⟨55, 59, 20, 20, 1, 6, 1, 27, 0, 27, 1, 77⟩,
  ⟨55, 59, 21, 21, 1, 7, 1, 27, 0, 27, 1, 78⟩,
  ⟨60, 63, 20, 21, 1, 7, 1, 28, 0, 28, 1, 79⟩,
  ⟨64, 68, 17, 18, 1, 6, 1, 27, 0, 27, 1, 76⟩,
  ⟨69, 73, 17, 18, 1, 6, 1, 27, 0, 27, 1, 78⟩,
  ⟨64, 73, 19, 19, 1, 6, 1, 28, 0, 28, 1, 79⟩,
  ⟨74, 82, 17, 18, 1, 6, 1, 28, 0, 28, 1, 80⟩,
  ⟨74, 77, 19, 19, 1, 6, 1, 29, 0, 29, 1, 82⟩,
  ⟨64, 68, 20, 20, 1, 6, 1, 28, 0, 28, 1, 80⟩,
  ⟨64, 68, 21, 21, 1, 7, 1, 28, 0, 28, 1, 81⟩,
  ⟨69, 73, 20, 20, 1, 6, 1, 28, 0, 28, 1, 81⟩,
  ⟨69, 70, 21, 21, 1, 7, 1, 29, 0, 29, 1, 82⟩,
  ⟨45, 50, 22, 22, 1, 7, 1, 27, 0, 27, 1, 77⟩,
  ⟨45, 50, 23, 23, 1, 7, 1, 28, 0, 28, 1, 78⟩,
  ⟨51, 56, 22, 22, 1, 7, 1, 28, 0, 28, 1, 79⟩,
  ⟨51, 56, 23, 23, 1, 7, 1, 28, 0, 28, 1, 80⟩,
  ⟨45, 50, 24, 24, 1, 8, 1, 28, 0, 28, 1, 80⟩,
  ⟨51, 56, 24, 24, 1, 8, 1, 29, 0, 29, 1, 81⟩,
  ⟨45, 52, 25, 25, 1, 8, 1, 29, 0, 29, 1, 81⟩,
  ⟨45, 46, 26, 26, 1, 8, 1, 29, 0, 29, 1, 82⟩,
  ⟨57, 62, 22, 22, 1, 7, 1, 28, 0, 28, 1, 80⟩,
  ⟨57, 62, 23, 23, 1, 7, 1, 29, 0, 29, 1, 81⟩,
  ⟨63, 67, 22, 22, 1, 7, 1, 29, 0, 29, 1, 82⟩,
  ⟨57, 58, 24, 24, 1, 8, 1, 29, 0, 29, 1, 82⟩
]

private theorem g230NpTilesB_ok_0 : ((g230NpTilesB.drop 0).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_1 : ((g230NpTilesB.drop 6).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_2 : ((g230NpTilesB.drop 12).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_3 : ((g230NpTilesB.drop 18).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_4 : ((g230NpTilesB.drop 24).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_5 : ((g230NpTilesB.drop 30).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_6 : ((g230NpTilesB.drop 36).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_7 : ((g230NpTilesB.drop 42).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_8 : ((g230NpTilesB.drop 48).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_9 : ((g230NpTilesB.drop 54).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_10 : ((g230NpTilesB.drop 60).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_11 : ((g230NpTilesB.drop 66).take 6).all checkNpTile = true := by decide +kernel
private theorem g230NpTilesB_ok_12 : ((g230NpTilesB.drop 72).take 3).all checkNpTile = true := by decide +kernel
theorem g230NpTilesB_all_ok : g230NpTilesB.all checkNpTile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : g230NpTilesB.length = 75 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 6
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 0).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_0 _ hm
  by_cases h1 : i < 12
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 6).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 6, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_1 _ hm
  by_cases h2 : i < 18
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 12).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 12, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_2 _ hm
  by_cases h3 : i < 24
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 18).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 18, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_3 _ hm
  by_cases h4 : i < 30
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 24).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 24, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_4 _ hm
  by_cases h5 : i < 36
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 30).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 30, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_5 _ hm
  by_cases h6 : i < 42
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 36).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 36, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_6 _ hm
  by_cases h7 : i < 48
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 42).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 42, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_7 _ hm
  by_cases h8 : i < 54
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 48).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 48, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_8 _ hm
  by_cases h9 : i < 60
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 54).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 54, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_9 _ hm
  by_cases h10 : i < 66
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 60).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 60, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_10 _ hm
  by_cases h11 : i < 72
  · have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 66).take 6 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 66, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp g230NpTilesB_ok_11 _ hm
  have hm : g230NpTilesB[i] ∈ (g230NpTilesB.drop 72).take 3 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 72, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp g230NpTilesB_ok_12 _ hm

def g230NpTiles : List G230NpTile := g230NpTilesA ++ g230NpTilesB

theorem g230NpTiles_all_ok : g230NpTiles.all checkNpTile = true := by
  rw [g230NpTiles, List.all_append, g230NpTilesA_all_ok, g230NpTilesB_all_ok]; rfl

private theorem g230NpTiles_cover_fast :
    checkTileCoverJT (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      g230NpTiles 29 g230Sh0MaxB true = true := by
  decide +kernel

theorem g230NpTiles_cover :
    (List.range 29).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := g230Sh0MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          isPers24BShape2b b j t ||
          g230NpTiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  rw [List.all_eq_true]; intro kj hkj
  rw [List.all_eq_true]; intro kt hkt
  rw [List.all_eq_true]; intro kb hkb
  rw [List.mem_range] at hkj hkt hkb
  dsimp only at hkt hkb ⊢
  set blo := max 1 ((kj + 3 - (kt + 1) + 1) / 2)
  rcases checkTileCoverJT_point (·.b0) (·.b1) (·.j0) (·.j1) (·.t0) (·.t1)
      g230NpTiles 29 g230Sh0MaxB true g230NpTiles_cover_fast (b := kb + blo) hkj hkt (by omega) (by omega) with
    ⟨_, hp⟩ | ⟨T, hTm, h1, h2, h3, h4, h5, h6⟩
  · simp [hp]
  · rw [Bool.or_eq_true]; right
    rw [List.any_eq_true]
    exact ⟨T, hTm, decide_eq_true ⟨h1, h2, h3, h4, h5, h6⟩⟩

end Koala6978.Jet4.Subcase2bAncillaryDefs
