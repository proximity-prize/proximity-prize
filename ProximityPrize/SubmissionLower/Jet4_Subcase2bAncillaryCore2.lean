import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAux
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2b

set_option Elab.async true
-- merged module: Jet4_Subcase2bAncillaryDefsB
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bAncillaryDefsC
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bAncillaryCore
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# 100%-Sound 69.76 Ancillary Building Blocks & Tile Dispatchers (`Jet4_Subcase2bAncillaryCore`)

Provides all modular helper theorems consumed by `Jet4_Subcase2bAncillary`:
1. `minPrimes_card_le_mul_b`: Bézout card bound `(intersectionIdeal f Q).minimalPrimesFinset.card ≤ b(f) * b(Q)`.
2. `w17_extract_24K22_with_200_6976`: exact `∑ W17(fs) + ∑ W17(K_200) ≤ 580` extraction at `layerNeed24000_6976`.
3. `isKeptFactor_prod`, `kept_g230_prod_w17_le` (`≤ 229`), `kept_pr0_prod_w17_le` (`≤ 75`),
   `kept_p8k60_prod_w17_le` (`≤ 146`), and `isPers24B_of_kept_24K1` + `exists_Q_of_not_kept_24K1`.
4. `g230_bvp_out_factor_bound_76` (pure BVP matching `g230BvpOutCost`, returning `S_keep` card bound).
5. `g230_enx_sound_factor_bound_76` (ENX matching `g230EnxSoundCost`, with `Γ_sing`, `Γ_ni`, `Γ_prCut`, `Γ_cont`, `Γ_enx`).
6. Tile dispatchers: `g230_dispatch_p8k60`, `g230_dispatch_pr0`, `g230_dispatch_pnp`, `g230_dispatch_np`.
-/

namespace Koala6978.Jet4.Subcase2bAncillaryCore

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal cycleLength markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 jetColumns24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower
  r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen
  height_comap_genToGeo_eq orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mem_symPow
  orderAtPrimeGen_mul)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff
  not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont bkk_4cut_gen_5D_bvp_cov bkk_4cut_gen_5D_enext_cov)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp
  mainSharedCostEnx w17RectLb)
open Koala6978.Jet4.Subcase2bSing (exists_bank_cut_Weff exists_bank_cut_of_not_kept
  not_orderAt_two_of_separant_ne_zero clearDenom_genJets
  pure_sing_bound_77 continued_marks_sing_bound_77)
open Koala6978.Jet4.Subcase2bSingRung (box4Finset_subset_jetColumns24000 not_isGeoKeptSurface_cut_rung
  w17_div_lower_bound)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncAux (isPers24B_of_kept_PR0)
open Koala6978.Jet4.Subcase2bAncillaryDefs
open scoped BigOperators Classical

/-! ### Section 1: Elementary Algebraic & Bézout Helpers -/

private theorem genToGeo_toGen_core (P : Row 4) : genToGeo (toGen P) = toGeneric P :=
  MvPolynomial.map_map _ _ P

private theorem toGen_injective_core : Function.Injective toGen :=
  MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)

private theorem not_dvd_separant_core {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  intro ⟨Q, hQ⟩
  have hne : separant F ≠ 0 := by
    intro h0
    have hneF : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hneF (fun u : Fin 4 →₀ ℕ => u 3)
    have ht_eq : m 3 = (shape F).t := by
      change m 3 = F.degreeOf 3; rw [MvPolynomial.degreeOf_eq_sup]; exact hm_eq.symm
    have hcoeff : (separant F).coeff (m - Finsupp.single (3 : Fin 4) 1) = (m 3 : Polynomial Geom) * F.coeff m := by
      change (MvPolynomial.pderiv (3 : Fin 4) F).coeff (m - Finsupp.single (3 : Fin 4) 1) = _
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 = m := by
        ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : (3 : Fin 4) = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp only [hi, ↓reduceIte, Nat.sub_zero, add_zero]
      have hval : ((m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) + 1 = m 3 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [hadd, ← Nat.cast_add_one, hval, mul_comm]
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hcp : CharP (Polynomial Geom) K1.p :=
      charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
    have hm3_ne : (m 3 : Polynomial Geom) ≠ 0 := by
      intro hc
      have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 3)).mp hc
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact (mul_ne_zero hm3_ne (MvPolynomial.mem_support_iff.mp hm)) hcoeff.symm
  have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
  have hsh := shape4_mul_eq (k := GenericField)
    (fun h => hF.ne_zero (toGen_injective_core (h.trans (map_zero _).symm)))
    (fun h => hQ0 (toGen_injective_core (h.trans (map_zero _).symm)))
  rw [← map_mul, ← hQ, shape4_toGen, shape4_toGen, shape4_toGen] at hsh
  have hsep_t : (shape (separant F)).t < (shape F).t := by
    change (MvPolynomial.pderiv (3 : Fin 4) F).degreeOf 3 < F.degreeOf 3
    have hsup_le : (MvPolynomial.pderiv (3 : Fin 4) F).support.sup (fun s => s 3) ≤ F.degreeOf 3 - 1 := by
      refine Finset.sup_le fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
        rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, zero_mul])
      have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'
      rw [Finsupp.add_apply, Finsupp.single_eq_same, ← MvPolynomial.degreeOf_eq_sup] at hle
      omega
    have ht1' : 0 < F.degreeOf 3 := ht1
    rw [MvPolynomial.degreeOf_eq_sup]
    exact lt_of_le_of_lt hsup_le (Nat.sub_lt ht1' Nat.one_pos)
  omega

private theorem isRelPrime_toGeneric_core {F Q : Row 4} (hF : Irreducible F) (hndvd : ¬ F ∣ Q) :
    IsRelPrime (toGeneric F) (toGeneric Q) := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
    (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
  intro r hrf hrq hr
  obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
  have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
    apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
  rcases hF.dvd_iff.mp (had hrf) with hu | hass
  · exact ha.not_isUnit hu
  · exact hndvd (hass.dvd.trans (had hrq))

theorem minPrimes_card_le_mul_b {f Q : Row 4} (hf : Irreducible f)
    (htop : 0 < (shape f).t) (hQ : ¬ f ∣ Q) :
    (intersectionIdeal f Q).minimalPrimesFinset.card ≤ (shape f).b * (shape Q).b := by
  classical
  have hcb := Koala6978.Jet4.Descent.cutCycle_bounds_77 hf htop hQ
  have hsum1 : ((intersectionIdeal f Q).minimalPrimesFinset.card : ℚ) ≤
      ∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) * affineDegree P := by
    have hcard_eq : ((intersectionIdeal f Q).minimalPrimesFinset.card : ℚ) =
        ∑ _P ∈ (intersectionIdeal f Q).minimalPrimesFinset, (1 : ℚ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum fun P hP => ?_
    have hPm := Ideal.mem_minimalPrimesFinset.mp hP
    have hspec := hcb.1 P hPm
    have hdeg1 : (1 : ℚ) ≤ affineDegree P :=
      K1_13_6_3_6.degree_at_least_one P hPm.isPrime.ne_top hspec.1
    have hlt_top : cycleLength (intersectionIdeal f Q) P hPm.isPrime < ⊤ :=
      lt_of_le_of_lt hspec.2.2 (ENat.natCast_lt_top _)
    have hcw1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal f Q) P := by
      have hen : (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℕ∞) =
          cycleLength (intersectionIdeal f Q) P hPm.isPrime := by
        simp only [K1_13_6_3.cycleWeight, dite_eq_left hPm.isPrime]
        exact ENat.natCast_toNat (ne_top_of_lt hlt_top)
      have : (1 : ℕ∞) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℕ∞) := by
        rw [hen]; exact hspec.2.1
      exact_mod_cast this
    have hcw1q : (1 : ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P : ℚ) := by
      exact_mod_cast hcw1
    simpa using mul_le_mul hcw1q hdeg1 zero_le_one (by positivity)
  exact_mod_cast hsum1.trans hcb.2

theorem orderAt_one_of_atJet_zero_core {P : Row 4} {S : Polynomial Geom}
    (h0 : atJet P S = 0) : OrderAt P S 1 := fun m hm => by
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
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  exact MvPolynomial.mem_support_iff.mp hm (hev ▸ h0)

private theorem inBox_of_supp_eq_core {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {r : ℕ} (hr : r ∈ Finset.Icc 1 B.maxOrder)
    {P : GenJets} (hPU : P ∈ B.U r) {Q : Row 4} (hsupp : Q.support = P.support) :
    InBox (shape Q) B.box := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).1
  · change K1_13.indexDegree Q ≤ B.box.j
    unfold K1_13.indexDegree
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.1
  · change Q.degreeOf 3 ≤ B.box.t
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.2

/-! ### Section 2: `24K@22 + shift-200` `W17` Extraction at `layerNeed24000_6976` (`≤ 580`) -/

private theorem foldl_range_add_core (g : ℕ → ℕ) (a0 : ℕ) :
    ∀ n, (List.range n).foldl (fun acc i => acc + g i) a0 = a0 + ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_add_core g a0 n, Finset.sum_range_succ, Nat.add_assoc]

private theorem finrank_le_sub_w17RectCandJ_core {cols : Finset JetExp} {Q0 J T sym L j0 : ℕ}
    (hcard : cols.card = sym)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T →
      Koala6978.Jet4.Subcase2bBoxUb.box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - Koala6978.Jet4.Subcase2bBudgets.w17RectCandJ Q0 J T L j0 := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  unfold Koala6978.Jet4.Subcase2bBudgets.w17RectCandJ; dsimp only
  split_ifs with h1 h2
  · simpa using htriv
  · have hle := Koala6978.Jet4.Subcase2bSing.finrank_sub_le_box4_rect hV_le h2
      (hsub_rect (min Q0 (L - 1 - 7 * min J (min Q0 j0))) (min J (min Q0 j0))
        (min T (min J (min Q0 j0) / 3)) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
      (by omega) hno_small
    rwa [hcard] at hle
  · simpa using htriv

private theorem finrank_le_sub_w17RectLb_core {cols : Finset JetExp} {Q0 J T sym L : ℕ}
    (hcard : cols.card = sym) (hJQ0 : J ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T →
      Koala6978.Jet4.Subcase2bBoxUb.box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - min sym (w17RectLb Q0 J T L) := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  suffices hraw : Module.finrank GenericField ↥V ≤ sym - w17RectLb Q0 J T L by omega
  unfold w17RectLb; dsimp only
  by_cases h0 : (L == 0) = true
  · rw [ite_eq_left h0]; simpa using htriv
  · rw [ite_eq_right h0]
    by_cases hfull : Q0 + 7 * J < L
    · rw [ite_eq_left hfull]
      have hle := Koala6978.Jet4.Subcase2bSing.finrank_sub_le_box4_rect hV_le hJQ0
        (hsub_rect Q0 J T le_rfl le_rfl le_rfl) (by omega) hno_small
      rwa [hcard] at hle
    · rw [ite_eq_right hfull]
      have hcand (j0 : ℕ) := finrank_le_sub_w17RectCandJ_core hcard hsub_rect hV_le hno_small (j0 := j0)
      have hmax : ∀ a b : ℕ, Module.finrank GenericField ↥V ≤ sym - a →
          Module.finrank GenericField ↥V ≤ sym - b → Module.finrank GenericField ↥V ≤ sym - max a b := by
        intro a b ha hb; by_cases h : a ≤ b
        · rwa [max_eq_right h]
        · rwa [max_eq_left (by omega)]
      refine hmax _ _
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _))))
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hcand _) ?_))
      split_ifs
      · exact hcand _
      · simpa using htriv

private theorem w17_kill_24K22_with_200_6976_sound {wr3 w200 R : ℕ}
    (hw200_hi : w200 ≤ 80) (hsum_ge : 581 ≤ wr3 + w200)
    (V : ℕ → Submodule GenericField GenJets)
    (hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp))
    (hV_need : layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r))
    (hno_small : ∀ r, 24 ≤ r → ∀ f : GenJets, f ≠ 0 → f ∈ V r →
      w17L24K22With200_6976 wr3 w200 r ≤ linWeight 1 7 0 (shape4 f)) : False := by
  let cols := jetColumns24000
  let sym := symCount24000
  have hcard : cols.card = sym := Koala6978.Jet4.Row4Bank24000.jetColumns24000_card
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv (r : ℕ) : Module.finrank GenericField ↥(V r) ≤ sym := by
    calc Module.finrank GenericField ↥(V r)
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono (hV_le r)
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  have hsub_rect : ∀ b0 j0' t0, b0 ≤ 28799 → j0' ≤ 13920 → t0 ≤ 4320 →
      Koala6978.Jet4.Subcase2bBoxUb.box4Finset b0 j0' t0 ⊆ cols :=
    fun _ _ _ hb hj ht => box4Finset_subset_jetColumns24000 hb hj ht
  let m := w200 / 2
  have hm40 : m ≤ 40 := by omega
  have hw200_le : 2 * m ≤ w200 := by omega
  have hwr3_le : 580 - 2 * m ≤ wr3 := by omega
  have hchk := checkW17Kill24K22With200_6976_ok hm40
  unfold checkW17Kill24K22With200_6976 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hchk_cut : 129600 < w17L24K22With200_6976 (580 - 2 * m) (2 * m) 511 := hchk.1
  have hchk_blk : w17Kill24K22With200Block_6976 (580 - 2 * m) (2 * m) 510 < layerNeed24000_6976 := hchk.2
  clear hchk
  set w200' := 2 * m
  set wr3' := 580 - 2 * m
  have hL_mono : ∀ r₁ r₂, r₁ ≤ r₂ → w17L24K22With200_6976 wr3' w200' r₁ ≤ w17L24K22With200_6976 wr3 w200 r₂ := by
    intro r₁ r₂ hr
    unfold w17L24K22With200_6976
    split_ifs with h1 h2 h3 h4 h5
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hwr3_le) 1)
    · have hmul := Nat.mul_le_mul (by omega : r₁ - 22 ≤ r₂ - 22) hwr3_le
      exact Nat.div_le_div_right (by omega)
    · omega
    · omega
    · have hmul1 := Nat.mul_le_mul (by omega : r₁ - 22 ≤ r₂ - 22) hwr3_le
      have hmul2 : 2 * (r₁ - 200) * w200' ≤ 2 * (r₂ - 200) * w200 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hw200_le
      exact Nat.div_le_div_right (by omega)
  have hzero_of_L : ∀ r, 24 ≤ r → 129600 < w17L24K22With200_6976 wr3' w200' r →
      Module.finrank GenericField ↥(V r) = 0 := fun r hr24 hLgt => by
    have hbot : V r = ⊥ := by
      rw [eq_bot_iff]; intro f hfV; by_contra hf0
      have hLf := (hL_mono r r le_rfl).trans (hno_small r hr24 f hf0 hfV)
      have hfj := hV_le r hfV
      have hcols_box : ∀ u ∈ cols, u.weight gradeWeight ≤ 32160 ∧ u.weight oldWeight ≤ 13920 := fun u hu => by
        have hx := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp hu
        exact ⟨hx.1, hx.2.1⟩
      have hfb : (shape4 f).b ≤ 32160 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).1
        have hwg : u.weight gradeWeight = u.sum fun _ e => e := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
        exact hwg ▸ h1
      have hfj' : (shape4 f).j ≤ 13920 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).2
        have hwo : u.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) u := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]; simp [oldWeight]
        exact hwo ▸ h1
      have hlw : linWeight 1 7 0 (shape4 f) ≤ 129600 := by
        unfold linWeight; simp only [one_mul, zero_mul, add_zero]; omega
      exact absurd (lt_of_lt_of_le hLgt hLf) (not_lt.mpr hlw)
    rw [hbot]; exact finrank_bot _ _
  have hsub1 : Finset.Icc 1 R ⊆ Finset.Icc 1 23 ∪ Finset.Icc 24 510 ∪ Finset.Icc 511 R := by
    intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
  have hsum1 := (Finset.sum_le_sum_of_subset (f := fun r => Module.finrank GenericField ↥(V r)) hsub1).trans
    ((Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _).trans
      (Nat.add_le_add_right (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _) _))
  have hlo : ∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r) ≤ 23 * sym := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 23, sym := Finset.sum_le_sum fun r _ => htriv r
      _ = 23 * sym := by simp
  have hhi : ∑ r ∈ Finset.Icc 511 R, Module.finrank GenericField ↥(V r) = 0 :=
    Finset.sum_eq_zero fun r hr => hzero_of_L r (by have := (Finset.mem_Icc.mp hr).1; omega)
      (lt_of_lt_of_le hchk_cut (by
        have hr511 : 511 ≤ r := (Finset.mem_Icc.mp hr).1
        unfold w17L24K22With200_6976
        have h1 : ¬ (511 ≤ 23) := by decide
        have h2 : ¬ (511 ≤ 200) := by decide
        have h3 : ¬ (r ≤ 23) := by omega
        have h4 : ¬ (r ≤ 200) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        have hm1 : (511 - 22) * wr3' ≤ (r - 22) * wr3' := Nat.mul_le_mul_right _ (by omega)
        have hm2 : 2 * (511 - 200) * w200' ≤ 2 * (r - 200) * w200' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
        exact Nat.div_le_div_right (by omega)))
  let blkTerm (k : ℕ) : ℕ :=
    let lo := k * 2
    let hi := min (lo + 2) (510 - 23)
    if lo < hi then
      let r_lo := 23 + lo + 1
      let L_lo := w17L24K22With200_6976 wr3' w200' r_lo
      if 129600 < L_lo then 0
      else (hi - lo) * (sym - min sym (w17RectLb 28799 13920 4320 L_lo))
    else 0
  have hblk_cov : ∀ n ≤ 260,
      ∑ r ∈ Finset.Icc 24 (23 + min (n * 2) (510 - 23)), Module.finrank GenericField ↥(V r) ≤
        ∑ k ∈ Finset.range n, blkTerm k := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      set lo := n * 2
      set hi := min (lo + 2) (510 - 23)
      have hmin_eq : min ((n + 1) * 2) (510 - 23) = hi := by dsimp only [hi, lo]; congr 1; ring
      rw [hmin_eq]
      have hsub_n : Finset.Icc 24 (23 + hi) ⊆
          Finset.Icc 24 (23 + min lo (510 - 23)) ∪ Finset.Icc (23 + lo + 1) (23 + hi) := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
      have hsp := (Finset.sum_le_sum_of_subset (f := fun r => Module.finrank GenericField ↥(V r)) hsub_n).trans
        (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _)
      have hpiece : ∑ r ∈ Finset.Icc (23 + lo + 1) (23 + hi), Module.finrank GenericField ↥(V r) ≤ blkTerm n := by
        dsimp only [blkTerm]
        change ∑ r ∈ Finset.Icc (23 + lo + 1) (23 + hi), Module.finrank GenericField ↥(V r) ≤
          if lo < hi then
            if 129600 < w17L24K22With200_6976 wr3' w200' (23 + lo + 1) then 0
            else (hi - lo) * (sym - min sym (w17RectLb 28799 13920 4320 (w17L24K22With200_6976 wr3' w200' (23 + lo + 1))))
          else 0
        split_ifs with hlt hcut
        · refine le_of_eq (Finset.sum_eq_zero fun r hr => ?_)
          have hrf := Finset.mem_Icc.mp hr
          have hLmono_self : w17L24K22With200_6976 wr3' w200' (23 + lo + 1) ≤
              w17L24K22With200_6976 wr3' w200' r := by
            unfold w17L24K22With200_6976
            have ha : ¬ (23 + lo + 1 ≤ 23) := by omega
            have hb : ¬ (r ≤ 23) := by omega
            simp only [ha, hb, ↓reduceIte]
            split_ifs with h200a h200b
            · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
            · have hm1 := Nat.mul_le_mul_right wr3' (by omega : 23 + lo + 1 - 22 ≤ r - 22)
              exact Nat.div_le_div_right (by omega)
            · omega
            · have hm1 := Nat.mul_le_mul_right wr3' (by omega : 23 + lo + 1 - 22 ≤ r - 22)
              have hm2 : 2 * (23 + lo + 1 - 200) * w200' ≤ 2 * (r - 200) * w200' :=
                Nat.mul_le_mul_right w200' (Nat.mul_le_mul_left 2 (by omega))
              exact Nat.div_le_div_right (by omega)
          exact hzero_of_L r (by omega) (lt_of_lt_of_le hcut hLmono_self)
        · calc _ ≤ ∑ _ ∈ Finset.Icc (23 + lo + 1) (23 + hi),
                  (sym - min sym (w17RectLb 28799 13920 4320 (w17L24K22With200_6976 wr3' w200' (23 + lo + 1)))) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hrf := Finset.mem_Icc.mp hr
                exact finrank_le_sub_w17RectLb_core hcard (by decide) hsub_rect (hV_le r)
                  (fun f hf0 hfV => (hL_mono (23 + lo + 1) r hrf.1).trans (hno_small r (by omega) f hf0 hfV))
            _ = (Finset.Icc (23 + lo + 1) (23 + hi)).card * _ := by rw [Finset.sum_const, smul_eq_mul]
            _ = (hi - lo) * _ := by rw [Nat.card_Icc]; congr 1; omega
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact hsp.trans (Nat.add_le_add (ih (by omega)) hpiece)
  have hmid : ∑ r ∈ Finset.Icc 24 510, Module.finrank GenericField ↥(V r) ≤ ∑ k ∈ Finset.range 260, blkTerm k := by
    have h := hblk_cov 260 le_rfl
    have heq : 23 + min (260 * 2) (510 - 23) = 510 := by decide
    rwa [heq] at h
  have hfold : w17Kill24K22With200Block_6976 wr3' w200' 510 = 23 * sym + ∑ k ∈ Finset.range 260, blkTerm k := by
    unfold w17Kill24K22With200Block_6976
    have hfn : (fun acc k =>
      let lo := k * 2
      let hi := min (lo + 2) (510 - 23)
      if lo < hi then
        let r_lo := 23 + lo + 1
        let L_lo := w17L24K22With200_6976 wr3' w200' r_lo
        if 129600 < L_lo then acc
        else
          let lb := w17RectLb 28799 13920 4320 L_lo
          acc + (hi - lo) * (symCount24000 - min symCount24000 lb)
      else acc) = (fun acc k => acc + blkTerm k) := by
      funext acc k; dsimp only [blkTerm, sym]; split_ifs <;> simp
    exact (congrArg (fun fn => (List.range 260).foldl fn (23 * sym)) hfn).trans (foldl_range_add_core blkTerm (23 * sym) 260)
  have htot_le : ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r) ≤
      w17Kill24K22With200Block_6976 wr3' w200' 510 := by
    rw [hfold]
    calc ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r)
        ≤ (∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 24 510, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 511 R, Module.finrank GenericField ↥(V r)) := hsum1
      _ = (∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 24 510, Module.finrank GenericField ↥(V r)) := by rw [hhi, add_zero]
      _ ≤ 23 * sym + ∑ k ∈ Finset.range 260, blkTerm k := Nat.add_le_add hlo hmid
  exact absurd (lt_of_le_of_lt (hV_need.trans htot_le) hchk_blk) (lt_irrefl _)

theorem w17_extract_24K22_with_200_6976 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K200 : Bank4Data Γ s)
    (h22_cols : B_24K22.cols = jetColumns24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976)
    (h22_sh : B_24K22.shift = 22)
    (h200_sh : B_24K200.shift = 200)
    (h_same_U : ∀ r, B_24K22.U r = B_24K200.U r)
    (h_same_max : B_24K22.maxOrder = B_24K200.maxOrder)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22 ZP)
    (K_200 : List (Row 4))
    (hK_irr : ∀ F ∈ K_200, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_200.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_200, IsKeptFactor B_24K200 (toGen F))
    (hK_disj : ∀ F ∈ K_200, ∀ ZP ∈ T, toGeneric F ∉ ZP)
    (hW200_hi : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 80) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 580 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let W_200 := (K_200.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_200.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, ∀ f, (∀ F ∈ K_200, (toGen F) ^ k ∣ f) → (K_gen.map (fun p => p ^ k)).prod ∣ f := by
    intro k f hdvd
    have haux : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) → l.Pairwise (fun A B => ¬ Associated A B) →
        (∀ p ∈ l, p ^ k ∣ f) → (l.map (fun p => p ^ k)).prod ∣ f := by
      intro l; induction l with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
        intro hi hpw hd
        rw [List.pairwise_cons] at hpw
        rw [List.map_cons, List.prod_cons]
        have ha : Irreducible a := hi a List.mem_cons_self
        have hda : a ^ k ∣ f := hd a List.mem_cons_self
        have hdtl : (tl.map (fun p => p ^ k)).prod ∣ f :=
          ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
        have hcop : IsRelPrime (a ^ k) (tl.map (fun p => p ^ k)).prod := by
          have hrel_list : ∀ ls : List GenJets, (∀ q ∈ ls, IsRelPrime a q) → IsRelPrime a ls.prod := by
            intro ls; induction ls with
            | nil => intro _; exact isRelPrime_one_right
            | cons x xs ihx =>
              intro h; rw [List.prod_cons]
              exact (h x List.mem_cons_self).mul_right (ihx fun y hy => h y (List.mem_cons_of_mem _ hy))
          refine IsRelPrime.pow_left (hrel_list _ fun q hq => ?_)
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          exact IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hab =>
            hpw.1 b hb (associated_of_dvd_dvd hab (ha.dvd_symm (hi b (List.mem_cons_of_mem _ hb)) hab)))
        exact hcop.mul_dvd hda hdtl
    exact haux K_gen hK_gen_irr hK_gen_pw (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_200 := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero (pow_ne_zero k hF_irr.ne_zero) htl.1, ?_⟩
        have hmul := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [hshape4_one]
          | succ m ihm =>
            rw [pow_succ]; have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k; have hshF := shape4_toGen F
        unfold linWeight at htl ⊢; rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]; linarith
    exact haux K_200 (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T, (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
    intro k ZP hZP hmem
    have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simp only [List.map_nil, List.prod_nil]; exact hZp.one_notMem
      | cons F tl ih =>
        intro hnot hm
        rw [List.map_cons, List.map_cons, List.prod_cons] at hm
        rcases hZp.mem_or_mem hm with hF | htl
        · exact hnot F List.mem_cons_self (by simpa [genToGeo_toGen_core] using hZp.mem_of_pow_mem k hF)
        · exact ih (fun G hG => hnot G (List.mem_cons_of_mem _ hG)) htl
    exact haux K_200 (fun F hF => hK_disj F hF ZP hZP) hmem
  let V : ℕ → Submodule GenericField GenJets := fun r =>
    if r ∈ Finset.Icc 1 B_24K22.maxOrder then B_24K22.U r else ⊥
  have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp) := fun r f hf => by
    dsimp only [V] at hf; split_ifs at hf with hr
    · rw [MvPolynomial.mem_restrictSupport_iff, ← h22_cols]; exact B_24K22.hsupp r hr f hf
    · simp only [Submodule.mem_bot] at hf; subst hf; exact Submodule.zero_mem _
  have hV_need : layerNeed24000_6976 ≤
      ∑ r ∈ Finset.Icc 1 B_24K22.maxOrder, Module.finrank GenericField ↥(V r) := by
    rw [← h22_need]
    refine B_24K22.hsum.trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    have hVr : V r = B_24K22.U r := ite_eq_left hr
    rw [hVr, B_24K22.hfin r hr]
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + W_200 ≤ 580 := by
    by_contra hno; push Not at hno
    let C_W := 581 - W_200
    have hmin : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 → C_W ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    refine w17_kill_24K22_with_200_6976_sound hW200_hi (show 581 ≤ C_W + W_200 by dsimp only [C_W]; omega) V hV_le hV_need ?_
    intro r hr24 f hf0 hfV
    dsimp only [V] at hfV; split_ifs at hfV with hr
    · have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
      let k200 := r - 200
      obtain ⟨q, hq⟩ := hK_prod_dvd k200 f (fun F hF => by
        by_cases hr200 : 201 ≤ r
        · have hr200_mem : r ∈ Finset.Icc (B_24K200.shift + 1) B_24K200.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
          have h := hK_kept F hF r hr200_mem f (h_same_U r ▸ hfV)
          rwa [h200_sh] at h
        · have h0 : k200 = 0 := by omega
          rw [h0, pow_zero]; exact one_dvd f)
      have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
      have hP := hK_prod_w k200
      have hmul := shape4_mul_eq hP.1 hq0
      have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
        (fun ZP => ZP.comap genToGeo)
        (fun ZP hZP => by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo)
        (fun ZP hZP => by rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1])
        (W_b := 1) (W_j := 7) (W_t := 0) (C_W := C_W) (r := r - 22)
        hmin hq0
        (fun ZP hZP => by
          have _ : ZP.IsPrime := (hT ZP hZP).1
          have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
          have hht2 : (ZP.comap genToGeo).height = 2 := by
            rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1]
          have hsym_f := (hT ZP hZP).2.2 r hr22 f hfV
          rw [h22_sh] at hsym_f
          have hord_f : r - 22 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f :=
            orderAtPrimeGen_ge_of_mem_symPow _ (r - 22) f hf0 (hsym_f inferInstance)
          have hord_mul : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f =
              Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) (K_gen.map (fun p => p ^ k200)).prod +
              Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) q := by
            rw [hq]; exact orderAtPrimeGen_mul _ hht2 hP.1 hq0
          have hord_P : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) (K_gen.map (fun p => p ^ k200)).prod = 0 :=
            Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ (hK_prod_notMem k200 ZP hZP)
          exact Ideal.pow_le_pow_right (by omega) (orderAtPrimeGen_mem_symPow (ZP.comap genToGeo) q))
      have hlw_eq : linWeight 1 7 0 (shape4 f) = k200 * W_200 + linWeight 1 7 0 (shape4 q) := by
        rw [hq]; unfold linWeight at hP ⊢; rw [hmul.1, hmul.2.1]; omega
      rw [hlw_eq]
      unfold w17L24K22With200_6976
      have ha : ¬ (r ≤ 23) := by omega
      simp only [ha, ↓reduceIte]
      split_ifs with h200
      · exact (Nat.div_le_div_right (by omega : (r - 22) * C_W + 1 ≤ (r - 22) * C_W + 1)).trans (by omega)
      · have hrew : 2 * (r - 200) * W_200 = 2 * (k200 * W_200) := by dsimp only [k200]; ring
        rw [hrew]; omega
    · simp only [Submodule.mem_bot] at hfV; exact absurd hfV hf0
  obtain ⟨g, hg0, hg_mem, hgW⟩ := hex_g
  let facsM := UniqueFactorizationMonoid.factors g
  have hfac_irr : ∀ q ∈ facsM, Irreducible q := fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hprod_ass : Associated facsM.prod g := UniqueFactorizationMonoid.factors_prod hg0
  have hclear_list : ∀ l : List GenJets, (∀ q ∈ l, Irreducible q) →
      ∃ fs : List (Row 4), (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum ∧
        ∀ q ∈ l, ∃ F ∈ fs, Associated q (toGen F) := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
    | cons q tl ih =>
      intro hi
      have hq_irr := hi q List.mem_cons_self
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_cov⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      obtain ⟨F, c, hF_irr, hc0, hF_eq, _, hF_sh⟩ :=
        Koala6978.Jet4.Subcase2b.clearDenom_irred_genToRow4 hq_irr
      have hcu : IsUnit (MvPolynomial.C c : GenJets) := (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      have hF_gen : Irreducible (toGen F) := by
        rw [hF_eq, mul_comm]; exact (associated_mul_unit_right q _ hcu).irreducible hq_irr
      refine ⟨F :: fs', fun G hG => by rcases List.mem_cons.mp hG with rfl | hG'; exact ⟨hF_irr, hF_gen⟩; exact hfs'_irr G hG', ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hF_sh, hfs'_sum]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨F, List.mem_cons_self, ?_⟩
          exact ⟨hcu.unit, by change x * MvPolynomial.C c = toGen F; rw [hF_eq, mul_comm]⟩
        · obtain ⟨G, hG, hA⟩ := hfs'_cov x hx'; exact ⟨G, List.mem_cons_of_mem _ hG, hA⟩
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := hclear_list facsM.toList (fun q hq => hfac_irr q (Multiset.mem_toList.mp hq))
  have hsum_w : (facsM.toList.map fun q => linWeight 1 7 0 (shape4 q)).sum = linWeight 1 7 0 (shape4 g) := by
    have hprod_ne : facsM.toList.prod ≠ 0 := by
      have h1 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
      rw [h1]; intro h0; obtain ⟨u, hu⟩ := hprod_ass; rw [h0, zero_mul] at hu; exact hg0 hu.symm
    have hprod_w : ∀ l : List GenJets, (∀ q ∈ l, q ≠ 0) →
        linWeight 1 7 0 (shape4 l.prod) = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons q tl ih =>
        intro hne
        have hq0 := hne q List.mem_cons_self
        have htl0 : tl.prod ≠ 0 := List.prod_ne_zero fun h0 => hne 0 (List.mem_cons_of_mem _ h0) rfl
        rw [List.prod_cons, List.map_cons, List.sum_cons]
        have hm := shape4_mul_eq hq0 htl0
        have hi := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        unfold linWeight at hi ⊢; rw [hm.1, hm.2.1]; omega
    have h1 := hprod_w facsM.toList (fun q hq => (hfac_irr q (Multiset.mem_toList.mp hq)).ne_zero)
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    have hsh_ass : shape4 facsM.prod = shape4 g := Koala6978.Jet4.Subcase2bRoute.shape4_of_associated hprod_ass
    rw [h2, hsh_ass] at h1; exact h1.symm
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hsum_w]; exact hgW, fun ZP hZP => ?_⟩
  have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
  have hgZ : g ∈ ZP.comap genToGeo := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg_mem ZP) hZP
  obtain ⟨u, hu⟩ := hprod_ass
  have hprodZ : facsM.toList.prod ∈ ZP.comap genToGeo := by
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    rw [h2]; have h3 : facsM.prod = g * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h3]; exact (ZP.comap genToGeo).mul_mem_right _ hgZ
  have hex_q : ∃ q ∈ facsM.toList, q ∈ ZP.comap genToGeo := by
    have haux : ∀ l : List GenJets, l.prod ∈ ZP.comap genToGeo → ∃ q ∈ l, q ∈ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro h; exact absurd h hZp.one_notMem
      | cons a tl ih =>
        intro h; rw [List.prod_cons] at h
        rcases hZp.mem_or_mem h with ha | htl
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨q, hq, hqZ⟩ := ih htl; exact ⟨q, List.mem_cons_of_mem _ hq, hqZ⟩
    exact haux facsM.toList hprodZ
  obtain ⟨q, hq_mem, hqZ⟩ := hex_q
  obtain ⟨F, hF_mem, ⟨v, hv⟩⟩ := hfs_cov q hq_mem
  refine ⟨F, hF_mem, ?_⟩
  have hFZ : toGen F ∈ ZP.comap genToGeo := by rw [← hv]; exact (ZP.comap genToGeo).mul_mem_right _ hqZ
  simpa [genToGeo_toGen_core] using hFZ

/-! ### Section 3: Kept-Product Envelopes (`G_230@0`, `PR0@0`, `Pers_8K60`, `24K@1`) -/

theorem isKeptFactor_prod {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    IsKeptFactor B (l.map toGen).prod := by
  intro r hr P hPU
  have haux : ∀ ls : List GenJets, (∀ p ∈ ls, Irreducible p) →
      ls.Pairwise (fun A B => ¬ Associated A B) →
      (∀ p ∈ ls, p ^ (r - B.shift) ∣ P) → ls.prod ^ (r - B.shift) ∣ P := by
    intro ls; induction ls with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
      intro hi hpw' hd
      rw [List.pairwise_cons] at hpw'
      rw [List.prod_cons, mul_pow]
      have ha := hi a List.mem_cons_self
      have hda := hd a List.mem_cons_self
      have hdtl := ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw'.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      have hcop : IsRelPrime (a ^ (r - B.shift)) (tl.prod ^ (r - B.shift)) := by
        refine IsRelPrime.pow_left (IsRelPrime.pow_right ?_)
        have hrel_l : ∀ xs : List GenJets, (∀ q ∈ xs, IsRelPrime a q) → IsRelPrime a xs.prod := by
          intro xs; induction xs with
          | nil => intro _; exact isRelPrime_one_right
          | cons x rest ihr =>
            intro h; rw [List.prod_cons]
            exact (h x List.mem_cons_self).mul_right (ihr fun y hy => h y (List.mem_cons_of_mem _ hy))
        refine hrel_l tl fun q hq => ha.isRelPrime_iff_not_dvd.mpr fun hab =>
          hpw'.1 q hq (associated_of_dvd_dvd hab (ha.dvd_symm (hi q (List.mem_cons_of_mem _ hq)) hab))
      exact hcop.mul_dvd hda hdtl
  exact haux (l.map toGen)
    (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hirr F hF)
    (List.pairwise_map.mpr hpw)
    (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hkept F hF r hr P hPU)

private theorem shape4_prod_eq_sums (l : List (Row 4)) (hne : ∀ F ∈ l, F ≠ 0) :
    (l.map toGen).prod ≠ 0 ∧
    (shape4 (l.map toGen).prod).b = (l.map fun F => (shape F).b).sum ∧
    (shape4 (l.map toGen).prod).j = (l.map fun F => (shape F).j).sum ∧
    (shape4 (l.map toGen).prod).t = (l.map fun F => (shape F).t).sum := by
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  induction l with
  | nil => simp [hshape4_one]
  | cons F tl ih =>
    have hF0 : toGen F ≠ 0 := fun h => hne F List.mem_cons_self (toGen_injective_core (h.trans (map_zero _).symm))
    obtain ⟨htl0, htb, htj, htt⟩ := ih (fun G hG => hne G (List.mem_cons_of_mem _ hG))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hm := shape4_mul_eq hF0 htl0
    rw [shape4_toGen] at hm
    exact ⟨mul_ne_zero hF0 htl0, by omega, by omega, by omega⟩

theorem kept_g230_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨308, 129, 43⟩) (hBs : B.symCount = 16136054) (hBn : B.layerNeed = 10544360) (hBsh : B.shift = 0)
    {P : GenJets} (hP0 : P ≠ 0) (ht1 : 1 ≤ (shape4 P).t) (hkept : IsKeptFactor B P) :
    3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 31 ∧ 1 ≤ (shape4 P).b ∧
      (shape4 P).b ≤ g230Sh0MaxB (shape4 P).j ∧ linWeight 1 7 0 (shape4 P) ≤ 229 := by
  have h3t := shape4_three_t_le_j P
  have hjt := shape4_j_le_two_b_add_t P
  have hj3 : 3 ≤ (shape4 P).j := by omega
  have hb1 : 1 ≤ (shape4 P).b := by omega
  have hj31 : (shape4 P).j ≤ 31 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 32) (t := 1) hb1 (by omega) ht1
      (by simp only [hBb, hBs, hBn, hBsh]; exact g230_sh0_j32_kill) hkept
  have hb_le : (shape4 P).b ≤ g230Sh0MaxB (shape4 P).j := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := g230Sh0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
      (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact g230_sh0_maxB_kill hj3 hj31) hkept
  have hw := List.all_eq_true.mp g230_sh0_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
  exact ⟨hj3, hj31, hb1, hb_le, by unfold linWeight; omega⟩

theorem kept_g230_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨308, 129, 43⟩) (hBs : B.symCount = 16136054) (hBn : B.layerNeed = 10544360) (hBsh : B.shift = 0)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (ht1 : ∀ F ∈ l, 1 ≤ (shape F).t) (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 229 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, hPt⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have ht1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).t := by
      rw [hPt, List.map_cons, List.sum_cons]; have := ht1 F List.mem_cons_self; omega
    have hres := (kept_g230_factor_shape B hBb hBs hBn hBsh hP0 ht1P hPkept).2.2.2.2
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

theorem kept_pr0_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨4024, 1679, 500⟩) (hBs : B.symCount = 427286700047) (hBn : B.layerNeed = pr714LayerNeed77) (hBsh : B.shift = 0)
    {P : GenJets} (hP0 : P ≠ 0) (ht1 : 1 ≤ (shape4 P).t) (hkept : IsKeptFactor B P) :
    3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 9 ∧ 1 ≤ (shape4 P).b ∧
      (shape4 P).b ≤ pr0Sh0MaxB (shape4 P).j ∧ linWeight 1 7 0 (shape4 P) ≤ 75 := by
  have h3t := shape4_three_t_le_j P
  have hjt := shape4_j_le_two_b_add_t P
  have hj3 : 3 ≤ (shape4 P).j := by omega
  have hb1 : 1 ≤ (shape4 P).b := by omega
  have hj9 : (shape4 P).j ≤ 9 := by
    by_contra hgt; push Not at hgt
    have hb4 : 4 ≤ (shape4 P).b := by omega
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 4) (j := 10) (t := 1) hb4 (by omega) ht1
      (by simp only [hBb, hBs, hBn, hBsh]; exact pr0_sh0_j10_kill) hkept
  have hb_le : (shape4 P).b ≤ pr0Sh0MaxB (shape4 P).j := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := pr0Sh0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
      (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact pr0_sh0_maxB_kill hj3 hj9) hkept
  have hw : pr0Sh0MaxB (shape4 P).j + 7 * (shape4 P).j ≤ 75 := by
    have hc : (shape4 P).j = 3 ∨ (shape4 P).j = 4 ∨ (shape4 P).j = 5 ∨ (shape4 P).j = 6 ∨
        (shape4 P).j = 7 ∨ (shape4 P).j = 8 ∨ (shape4 P).j = 9 := by omega
    rcases hc with h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨hj3, hj9, hb1, hb_le, by unfold linWeight; omega⟩

theorem kept_pr0_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨4024, 1679, 500⟩) (hBs : B.symCount = 427286700047) (hBn : B.layerNeed = pr714LayerNeed77) (hBsh : B.shift = 0)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (ht1 : ∀ F ∈ l, 1 ≤ (shape F).t) (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 75 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, hPt⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have ht1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).t := by
      rw [hPt, List.map_cons, List.sum_cons]; have := ht1 F List.mem_cons_self; omega
    have hres := (kept_pr0_factor_shape B hBb hBs hBn hBsh hP0 ht1P hPkept).2.2.2.2
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

theorem kept_p8k60_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 60)
    {P : GenJets} (hP0 : P ≠ 0) (hb1 : 1 ≤ (shape4 P).b) (hkept : IsKeptFactor B P) :
    linWeight 1 7 0 (shape4 P) ≤ 146 ∧
    (1 ≤ (shape4 P).t → 3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 20 ∧ (shape4 P).b ≤ p8k60MaxB (shape4 P).j) := by
  by_cases ht1 : 1 ≤ (shape4 P).t
  · have h3t := shape4_three_t_le_j P
    have hj3 : 3 ≤ (shape4 P).j := by omega
    have hj20 : (shape4 P).j ≤ 20 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 21) (t := 1) hb1 (by omega) ht1
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_j21_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k60MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k60MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
        (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_maxB_kill hj3 hj20) hkept
    have hw := List.all_eq_true.mp p8k60_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
    exact ⟨by unfold linWeight; omega, fun _ => ⟨hj3, hj20, hb_le⟩⟩
  · have hj20 : (shape4 P).j ≤ 20 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 21) (t := 0) hb1 (by omega) (Nat.zero_le _)
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_t0_j21_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k60T0MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k60T0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 0)
        (by omega) le_rfl (Nat.zero_le _) (by simp only [hBb, hBs, hBn, hBsh]; exact p8k60_t0_maxB_kill hj20) hkept
    have hw := List.all_eq_true.mp p8k60_t0_w17_le (shape4 P).j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hw
    exact ⟨by unfold linWeight; omega, fun h => absurd h ht1⟩

theorem kept_p8k60_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 60)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 146 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    obtain ⟨hP0, hPb, hPj, _⟩ := shape4_prod_eq_sums (F :: tl) (fun G hG h0 => (hirr G hG).ne_zero (by rw [h0, map_zero]))
    have hFb1 : 1 ≤ (shape F).b := by
      by_contra h0; push Not at h0
      have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => (hirr F List.mem_cons_self).ne_zero (by rw [hC, h, map_zero])
      exact (hirr F List.mem_cons_self).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hb1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).b := by
      rw [hPb, List.map_cons, List.sum_cons]; omega
    have hres := (kept_p8k60_factor_shape B hBb hBs hBn hBsh hP0 hb1P hPkept).1
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

private theorem k24_1_j10_kill :
    checkFactorFailBox4 32160 13920 4320 1 10 1 symCount24000 layerNeed24000_6976 1 = true := by decide +kernel

private theorem k24_1_maxB_ok :
    (List.range 7).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320
        (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j + 1) j 1 symCount24000 layerNeed24000_6976 1) = true := by
  decide +kernel

theorem isPers24B_of_kept_24K1 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 B_24K60 : Bank4Data Γ s)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K1.U r)
    (h_same_max : B_24K60.maxOrder = B_24K1.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept1 : IsKeptFactor B_24K1 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj9 : (shape F).j ≤ 9 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero (b := 1) (j := 10) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact k24_1_j10_kill) hkept1
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_1_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K1 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h1_box, h1_sym, h1_need, h1_sh]; exact hchk) hkept1
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, by omega⟩, hb_le⟩
  · intro r hr P hPU
    have hr1 : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept1 r hr1 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K1.shift)).trans hd

theorem exists_Q_of_not_kept_24K1 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 : Bank4Data Γ s) (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p)
    (hnot : ¬ IsKeptFactor B_24K1 (toGen F)) :
    ∃ Q' : Row 4, ¬ F ∣ Q' ∧ (shape Q').b ≤ 32160 ∧
      ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsKeptSurface B_24K1 W →
        toGeneric F ∈ W →
        W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset ∪
            (intersectionIdeal F Q').minimalPrimesFinset := by
  classical
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 ht_lt
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  unfold IsKeptFactor at hnot; push Not at hnot
  obtain ⟨r, hr, P, hPU, hndvd⟩ := hnot
  have hP0 : P ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hr1 : r ∈ Finset.Icc 1 B_24K1.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, _⟩ := B_24K1.hclear r hr1 P hPU hP0
  have hnot_dvdQ : ¬ toGen F ^ (r - B_24K1.shift) ∣ toGen Q_orig := fun hd => by
    rw [hQgen] at hd
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (by
        intro h0; exact hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
    exact hndvd (hcu.dvd_mul_left.mp hd)
  have hstrip : ∀ n, ¬ toGen F ^ n ∣ toGen Q_orig →
      ∃ (k : ℕ) (P' : GenJets), k < n ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
    intro n; induction n with
    | zero => intro h; exact absurd (by simp) h
    | succ m ih =>
      intro hnd
      by_cases hm : toGen F ^ m ∣ toGen Q_orig
      · obtain ⟨P', hP'⟩ := hm
        exact ⟨m, P', Nat.lt_succ_self m, fun ⟨R', hR'⟩ => hnd ⟨R', by rw [hP', hR', pow_succ]; ring⟩, hP'⟩
      · obtain ⟨k, P', hkm, hnd', heq⟩ := ih hm; exact ⟨k, P', by omega, hnd', heq⟩
  obtain ⟨k, P', hk_lt, hF_not_P', hQ_eq⟩ := hstrip (r - B_24K1.shift) hnot_dvdQ
  have hP'0 : P' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ_eq
    exact hQ0 (toGen_injective_core (hQ_eq.trans (map_zero _).symm))
  obtain ⟨Q', d, hQ'0, hd0, hQ'gen⟩ := clearDenom_genJets P' hP'0
  have hdu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) :=
    (isUnit_iff_ne_zero.mpr (by
      intro h0; exact hd0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
  have hF_not_Q' : ¬ toGen F ∣ toGen Q' := fun hd => hF_not_P' (hdu.dvd_mul_left.mp (hQ'gen ▸ hd))
  have hF_not_row : ¬ F ∣ Q' := fun ⟨R, hR⟩ => hF_not_Q' ⟨toGen R, by rw [hR, map_mul]⟩
  have hrel_Q' := isRelPrime_toGeneric_core hF hF_not_row
  have hQb : (shape Q').b ≤ 32160 := by
    have hQbox := inBox_of_supp_eq_core B_24K1 hr1 hPU hQsupp
    have hm1 := shape4_mul_eq (pow_ne_zero k hF_gen.ne_zero) hP'0
    have hm2 := shape4_mul_eq (show (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) ≠ 0 from hdu.ne_zero) hP'0
    rw [← hQ_eq, shape4_toGen] at hm1
    rw [← hQ'gen, shape4_toGen] at hm2
    have hd_b : (shape4 (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets)).b = 0 := by
      simp [shape4, MvPolynomial.totalDegree_C]
    have h1 := hQbox.1; rw [h1_box] at h1; dsimp only at h1; have hm1b := hm1.1; have hm2b := hm2.1; omega
  have hmin_of_le (Q : Row 4) (hrelQ : IsRelPrime (toGeneric F) (toGeneric Q))
      (W : Ideal GeoJets) (hWp : W.IsPrime) (hWht : W.height = 2)
      (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
      W ∈ (intersectionIdeal F Q).minimalPrimesFinset := by
    have hle : intersectionIdeal F Q ≤ W := by
      rw [intersectionIdeal, Ideal.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hFW
      · rw [Set.mem_singleton_iff.mp hx']; exact hQW
    have _ : W.IsPrime := hWp
    obtain ⟨W0, hW0m, hW0le⟩ := Ideal.exists_minimalPrimes_le hle
    have hW0ht : W0.height = 2 :=
      K1_13_6_1_2.pair_height (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrelQ hW0m
    have hEq : W0 = W := by
      by_contra hne
      have hlt : W0 < W := lt_of_le_of_ne hW0le hne
      have _ : W0.IsPrime := hW0m.isPrime
      have hle_ht := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hW0ht, hWht] at hle_ht
      exact absurd hle_ht (by decide)
    rw [← hEq]; exact Ideal.mem_minimalPrimesFinset.mpr hW0m
  refine ⟨Q', hF_not_row, hQb, fun W hWp hWht hWkept hFW => ?_⟩
  have _ : W.IsPrime := hWp
  have hWcP : (W.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
  have _ : (W.comap genToGeo).IsPrime := hWcP
  have hht2 : (W.comap genToGeo).height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
  by_cases hP'mem : P' ∈ W.comap genToGeo
  · have hQ'W : toGeneric Q' ∈ W := by
      have h1 : toGen Q' ∈ W.comap genToGeo := by rw [hQ'gen]; exact Ideal.mul_mem_left _ _ hP'mem
      simpa [genToGeo_toGen_core] using h1
    exact Finset.mem_union_right _ (hmin_of_le Q' hrel_Q' W hWp hWht hFW hQ'W)
  · have hsym := hWkept r hr P hPU
    have hordP : r - B_24K1.shift ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P :=
      orderAtPrimeGen_ge_of_mem_symPow _ (r - B_24K1.shift) P hP0 (hsym hWcP)
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (by
        intro h0; exact hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)))).map MvPolynomial.C
    have hordQ : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen Q_orig) =
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P := by
      rw [hQgen, orderAtPrimeGen_mul _ hht2 hcu.ne_zero hP0,
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ (fun h =>
          hWcP.ne_top ((Ideal.eq_top_iff_one _).mpr
            (by obtain ⟨v, hv⟩ := hcu.exists_right_inv; rw [← hv]; exact Ideal.mul_mem_right _ _ h))), zero_add]
    have hord_pow : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen Q_orig) =
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ k) +
        Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P' := by
      rw [hQ_eq]; exact orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hF_gen.ne_zero) hP'0
    have hord_Fk : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ k) =
        k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      have haux : ∀ m : ℕ, Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F ^ m) =
          m * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
        intro m; induction m with
        | zero =>
          simp only [pow_zero, zero_mul]
          exact Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ hWcP.one_notMem
        | succ m ihm =>
          rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hF_gen.ne_zero) hF_gen.ne_zero, ihm]; ring
      exact haux k
    have hord_P' : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) P' = 0 :=
      Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ hP'mem
    have hordF2 : 2 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      have hge : k < k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) := by omega
      by_contra hlt; push Not at hlt
      have hle1 : k * Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ k * 1 :=
        Nat.mul_le_mul_left k (by omega)
      omega
    have hpd_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
      ext m; simp [toGen, separant, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    have hsep_ne : toGen (separant F) ≠ 0 := by
      intro h0; exact hproper_sep (by
        have hs0 : separant F = 0 := toGen_injective_core (h0.trans (map_zero _).symm)
        rw [hs0]; exact dvd_zero F)
    have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen F) ≠ 0 := by rwa [hpd_eq]
    have hord_sep : 1 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (W.comap genToGeo) (toGen (separant F)) := by
      have h1 := Koala6978.Jet4.Subcase2b.orderAtPrimeGen_pderiv_ge (W.comap genToGeo) 3 hF_gen.ne_zero hpd_ne
      rw [hpd_eq] at h1; omega
    have hsepW : toGeneric (separant F) ∈ W := by
      have hmem : toGen (separant F) ∈ W.comap genToGeo := by
        by_contra hnotm
        have h0 := Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) hnotm
        omega
      simpa [genToGeo_toGen_core] using hmem
    exact Finset.mem_union_left _ (hmin_of_le (separant F) hrel_sep W hWp hWht hFW hsepW)

/-! ### Section 4: `g230_bvp_out_factor_bound_76` & `g230_enx_sound_factor_bound_76` -/

private theorem pureSing_j3t1_ccut_ge :
    (List.range 309).all (fun b1 =>
      let pb := max b1 3
      let bf := max pb 5
      let c0 : BJHCap := (bf, 4, 0)
      let c0_sep : BJHCap := (max (pb - 1) 4, 4, 0)
      let c2_s : BJHCap := (max bf 6, 6, 1)
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (10667, 4667, 0) (10667, 4667, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (10667, 13920, 0) (10667, 13920, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (32160, 4667, 0) (32160, 4667, 0)) 13824) &&
      decide (b1 ≤ cdivNat (bjhMixFast c0 c0_sep c2_s (32160, 13920, 0) (32160, 13920, 0)) 13824)) = true := by
  decide +kernel

private theorem pureSingCost_le_pureSingCostGen {b1 j1 t1 lZ : ℕ} {c_out : BJHCap}
    (hb1 : b1 ≤ 308) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_std : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920)) :
    Koala6978.Jet4.Subcase2bBudgets.pureSingCost b1 j1 t1
        (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 ≤
      pureSingCostGen b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 := by
  unfold Koala6978.Jet4.Subcase2bBudgets.pureSingCost
  by_cases h31 : (j1 == 3 && t1 == 1) = true
  · rw [ite_eq_left h31]
    simp only [Bool.and_eq_true, beq_iff_eq] at h31
    rcases h31 with ⟨rfl, rfl⟩
    have hchk := List.all_eq_true.mp pureSing_j3t1_ccut_ge b1 (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0 hc_out_std; subst hc_out_t0
    unfold pureSingCostGen; dsimp only
    rcases hc_out_std.1 with rfl | rfl <;> rcases hc_out_std.2 with rfl | rfl
    · exact hchk.1.1.1.trans (Nat.le_add_left _ _)
    · exact hchk.1.1.2.trans (Nat.le_add_left _ _)
    · exact hchk.1.2.trans (Nat.le_add_left _ _)
    · exact hchk.2.trans (Nat.le_add_left _ _)
  · rw [ite_eq_right h31]; rfl

theorem g230_bvp_out_factor_bound_76_pair {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ}
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hl1 : 1 ≤ l1)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 308) (hj1_cap : j1 ≤ 129) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230BvpOutCost b1 j1 t1 c1 l1 c_out lZ c_out lZ ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W)) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  classical
  have hc_out_pos1 : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1 :=
    ⟨by rcases hc_out_pos.1 with h | h <;> omega, by rcases hc_out_pos.2 with h | h <;> omega⟩
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hFb1 : 1 ≤ (shape F).b := by omega
  have hb1 : 1 ≤ b1 := hFb1.trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  let S_keep_sep := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep_Q₁ := (intersectionIdeal F Q₁).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep := S_keep_sep ∪ S_keep_Q₁
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  have hrem_sub : Γ_rem ⊆ Γ_F := Finset.sdiff_subset
  let Γ_sing := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_out W
  have hsing_card : Γ_sing.card ≤
      pureSingCostGen b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 := by
    have h1 := pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)) hF hF_box
      ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      hch_out hc_out_t0 (l_cut := lZ) (multW := 1) (by omega) le_rfl S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγR := (Finset.mem_filter.mp hγ).1
        have hγF := hrem_sub hγR
        have hnotK : γ ∉ Γ_keep := (Finset.mem_sdiff.mp hγR).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩), hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
    exact h1.trans (pureSingCost_le_pureSingCostGen (hb1_cap.trans (by decide)) hc_out_t0 hc_out_pos)
  let p_f : Shape := ⟨max b1 j1, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hreg_card := Koala6978.Jet4.Subcase2b5D.bkk_4cut_gen_5D_bvp
    (hm.mono ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)))
    F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
    (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
    Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
    false true false
    (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
    (by dsimp [p_f]; have h1 : max b1 j1 ≤ 308 := by omega
        have h2 : 308 * 35000 < K1.p := by decide
        exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) h2)
    c_out hch_out hc_out_t0 hc_out_pos1 (lZ := lZ) (by omega)
    S_keep_Q₁ (by simp) (by simp)
    (fun γ hγ W hW hWle => by
      have hγR := (Finset.mem_filter.mp hγ).1
      exact (Finset.mem_sdiff.mp hγR).2 (Finset.mem_filter.mpr ⟨hrem_sub hγR, W, Finset.mem_union_right _ hW, hWle⟩))
    (fun _ => F)
    (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
      have hγf := Finset.mem_filter.mp hγ
      refine ⟨⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩,
        (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
        fun hsepW => hγf.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
        fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp hγ').1), (Finset.mem_filter.mp hγ').2⟩⟩)
    (fun W hWm hWnot _ _ => by
      have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk => hWnot (Finset.mem_filter.mpr ⟨hWm, hk⟩)
      obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
      have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
      have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
      rw [hBout_sh] at hQord
      exact Or.inl ⟨rfl, Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
  dsimp only [p_f] at hreg_card
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  have hcov_rem : Γ_rem ⊆ Γ_sing ∪ Γ_reg := fun γ hγ => by
    by_cases hs : atJet (separant F) (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
  have htot := (Finset.card_le_card hcov_rem).trans (Finset.card_union_le _ _)
  have hS_card : S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 := by
    have h1 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper_sep)
    have h2 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper₁)
    have hsep_b : (shape (separant F)).b ≤ (shape F).b := by
      have := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1
      exact this.trans (Nat.sub_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hsep_b)) (h2.trans (Nat.mul_le_mul_left _ hQ₁b)))
  refine ⟨Γ_keep, S_keep, Finset.filter_subset _ _, hS_card, ?_, ?_, fun γ hγ => (Finset.mem_filter.mp hγ).2⟩
  · unfold g230BvpOutCost
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] at hreg_card ⊢
    rw [hc1_eq] at hreg_card
    rw [add_comm]
    exact htot.trans (Nat.add_le_add hsing_card hreg_card)
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWq
    · have hWf := Finset.mem_filter.mp hWs
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hmin, hWf.2, Or.inl hmin.le⟩
    · have hWf := Finset.mem_filter.mp hWq
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hmin, hWf.2, Or.inr hmin.le⟩

theorem g230_bvp_out_factor_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ}
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hl1 : 1 ≤ l1)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 308) (hj1_cap : j1 ≤ 129) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230BvpOutCost b1 j1 t1 c1 l1 c_out lZ c_out lZ ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  obtain ⟨Γ_k, S_k, h1, h2, h3, h4, h5⟩ := g230_bvp_out_factor_bound_76_pair hm hsub B_out
    hc1_t0 hc1_ch hc1_pos hc1_bcap hl1 hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hBout_sh
    hF hproper₁ hQ₁b hQ₁j hQ₁ord hF_box ht1 hb1_cap hj1_cap ht1_ge h3t1 hon
  exact ⟨Γ_k, S_k, h1, h2, h3, fun W hW => let h := h4 W hW; ⟨h.1, h.2.1, h.2.2.1⟩, h5⟩

theorem g230_enx_sound_factor_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ} (addPr : Bool)
    (hc1_t0 : c1.2.2 = 0) (hc1_ch : c1.2.1 ≤ c1.1) (hc1_pos : 1 ≤ c1.1 ∧ 1 ≤ c1.2.1)
    (hc1_bcap : c1.1 ≤ 35000) (hc1_jcap : c1.2.1 ≤ 15000) (hl1 : 1 ≤ l1) (hl1_cap : l1 ≤ 500)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000)
    (hBout_sh : B_out.shift + 1 = lZ) (hlZ_cap : lZ ≤ 500)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F)
    {Q₁ Q_PR : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁b : (shape Q₁).b ≤ c1.1) (hQ₁j : (shape Q₁).j ≤ c1.2.1)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (haddPr_eq : addPr = false → Q₁ = Q_PR)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 120) (hj1_cap : j1 ≤ 45) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 ∧
      (Γ_F \ Γ_keep).card ≤ g230EnxSoundCost b1 j1 t1 c1 l1 c_out lZ c_out lZ addPr ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_out W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  classical
  have hc_out_pos1 : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1 :=
    ⟨by rcases hc_out_pos.1 with h | h <;> omega, by rcases hc_out_pos.2 with h | h <;> omega⟩
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hFb1 : 1 ≤ (shape F).b := by omega
  have hb1 : 1 ≤ b1 := hFb1.trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_core hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hrel_sep := isRelPrime_toGeneric_core hF hproper_sep
  have hrel₁ := isRelPrime_toGeneric_core hF hproper₁
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  let pb := max b1 j1
  let bf := max pb (max (j1 + 1) 5)
  let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133669
  let c4B : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
  let p_f : Shape := ⟨pb, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hF_pf : InBox (shape F) p_f := ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
  have hprod_lt : p_f.b * c1.1 < K1.p := by
    have h1 : p_f.b ≤ 120 := by dsimp [p_f, pb]; omega
    have h2 : 120 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hc1_bcap) h2
  let AllQ1 := (intersectionIdeal F Q₁).minimalPrimesFinset
  let S_keep_sep := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep_Q₁ := AllQ1.filter fun W => IsGeoKeptSurface B_out W
  let S_keep := S_keep_sep ∪ S_keep_Q₁
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  have hrem_sub : Γ_rem ⊆ Γ_F := Finset.sdiff_subset
  let Γ_sing := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  let S_rem := AllQ1 \ S_keep_Q₁
  let S_ni := S_rem.filter fun W => ¬ Invariant F W
  let S_pr := S_rem.filter fun W => Invariant F W ∧ addPr = true ∧ toGeneric Q_PR ∉ W
  let S_good := S_rem.filter fun W => Invariant F W ∧ (addPr = false ∨ toGeneric Q_PR ∈ W)
  let Γ_ni := Γ_reg.filter fun γ => ∃ W ∈ S_ni, W ≤ markIdeal (extend (s γ))
  let Γ_pr := Γ_reg.filter fun γ => ∃ W ∈ S_pr, W ≤ markIdeal (extend (s γ))
  let Γ_cont := Γ_reg.filter fun γ => ∃ W ∈ S_good, W ≤ markIdeal (extend (s γ)) ∧
    (toGeneric (K1_13_6.membershipTest F) ∈ W ∨
      ∃ C4 : Ideal GeoJets, toGeneric (K1_13_6.membershipTest F) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest F)).IsMinimalPrime C4 ∧ Invariant F C4 ∧ C4 ≤ markIdeal (extend (s γ)))
  let Γ_enx := Γ_reg \ (Γ_ni ∪ Γ_pr ∪ Γ_cont)
  -- 1. `Γ_sing` via `pure_sing_bound_77`!
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_out W
  have hsing_card : Γ_sing.card ≤ pureSingCostGen b1 j1 t1 c0 c_out lZ 1 := by
    have h1 := pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)) hF hF_box
      ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      hch_out hc_out_t0 (l_cut := lZ) (multW := 1) (by omega) le_rfl S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγR := (Finset.mem_filter.mp hγ).1
        have hγF := hrem_sub hγR
        have hnotK : γ ∉ Γ_keep := (Finset.mem_sdiff.mp hγR).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩), hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
    exact h1.trans (pureSingCost_le_pureSingCostGen (hb1_cap.trans (by decide)) hc_out_t0 hc_out_pos)
  -- 2. `Γ_ni` via `bkk_4cut_gen_5D_bvp_cov` (`includeInv = true, hasS0 = false, noS2 = false`)!
  have hni_sub : Γ_ni ⊆ Γ := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub))
  have hni_card : Γ_ni.card ≤ mainSharedCostBvp c0 c1 c2 c1 c4B l1 1 + bvpTerm c0 c1 c2 c3p c4B 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) := by
    have h1 := bkk_4cut_gen_5D_bvp_cov (hm.mono hni_sub)
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
      true false false
      (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
      (fun _ => hprod_lt) (c1.1, c1.2.1, 0) ⟨by simp, hc1_ch⟩ rfl hc1_pos (lZ := 1) le_rfl
      (AllQ1 \ S_ni) (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) (by simp)
      (fun γ hγ => by
        obtain ⟨W, hWni, hWle⟩ := (Finset.mem_filter.mp hγ).2
        have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWni).1).1
        exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWni, hWle⟩)
      (fun _ => F)
      (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
        have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
        refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          fun hsepW => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
          fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).1),
            (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2⟩⟩)
      (fun W hWm hnot _ _ => by
        have hWni : W ∈ S_ni := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        exact Or.inr ⟨rfl, rfl, (Finset.mem_filter.mp hWni).2⟩)
    dsimp only [p_f] at h1
    rw [hc1_eq] at h1
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] using h1
  -- 3. `Γ_pr` via `bkk_4cut_gen_5D_bvp_cov` (`includeInv = false, hasS0 = true, noS2 = false`) when `addPr = true`!
  have hpr_sub : Γ_pr ⊆ Γ := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub))
  have hpr_card : Γ_pr.card ≤ if addPr then
      mainSharedCostBvp c0 c1 c2 (4024, 1679, 0) c4B l1 1 +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 (4024, 1679, 0) (4024, 1679, 0)) (13824 * l1)
    else 0 := by
    cases hadd : addPr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : Γ_pr = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
        obtain ⟨W, hWpr, _⟩ := (Finset.mem_filter.mp hγ).2
        have := (Finset.mem_filter.mp hWpr).2.2.1; rw [hadd] at this; exact absurd this (by decide)
      rw [hemp]; simp
    · simp only [↓reduceIte]
      have h1 := bkk_4cut_gen_5D_bvp_cov (hm.mono hpr_sub)
        F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
        (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
        Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩ hl1
        false true false
        (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (fun h => absurd h (by decide)) (4024, 1679, 0) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (lZ := 1) le_rfl
        (AllQ1 \ S_pr) (by simp) (by simp)
        (fun γ hγ => by
          obtain ⟨W, hWpr, hWle⟩ := (Finset.mem_filter.mp hγ).2
          have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWpr).1).1
          exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWpr, hWle⟩)
        (fun _ => F)
        (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
          have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
          refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
            fun hsepW => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
            fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).1),
              (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2⟩⟩)
        (fun W hWm hnot _ _ => by
          have hWpr : W ∈ S_pr := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
          exact Or.inl ⟨rfl, Q_PR, hQPR_box.1, hQPR_box.2, (Finset.mem_filter.mp hWpr).2.2.2,
            fun γ hγ _ => hQPR_ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2⟩)
      dsimp only [p_f] at h1
      rw [hc1_eq] at h1
      simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, mul_one,
        Nat.sub_self, max_eq_left (Nat.zero_le 1), decide_eq_true_eq] using h1
  -- 4. `Γ_cont` via `continued_marks_sing_bound_77` (since `toGeneric Q_PR ∈ W → intersectionIdeal F Q_PR ≤ W`!)
  have hcont_card : Γ_cont.card ≤ 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * c1.1) + 2 * 133671 * (bf * c1.1) := by
    refine continued_marks_sing_bound_77 (Γc := Γ_cont) hm
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)))
      BadPairs hBad (fun γ hγ => hnot_g2 γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
      F Q₁ hF ht1 hproper₁ (bF := bf) (bQ1 := c1.1)
      (hF_box.1.trans ((le_max_left b1 j1).trans (le_max_left _ _))) hQ₁b
      (fun _ => F) (fun _ _ => hF_box.1.trans ((le_max_left b1 j1).trans (le_max_left _ _)))
      (fun γ hγ => by
        obtain ⟨W, hWgood, hWle, hcont⟩ := (Finset.mem_filter.mp hγ).2
        have hWspec := (Finset.mem_filter.mp hWgood).2
        have hWAll := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWgood).1).1
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWAll
        have hγreg := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
        have hFW : toGeneric F ∈ W := hWm.1.2 (Ideal.subset_span (Set.mem_insert _ _))
        have hQPRW : toGeneric Q_PR ∈ W := by
          rcases hWspec.2 with haddF | hmem
          · rw [← haddPr_eq haddF]; exact hWm.1.2 (Ideal.subset_span (Or.inr rfl))
          · exact hmem
        have hsepW : toGeneric (separant F) ∉ W := fun hs => hγreg.2 (K1_13_6_1.mem_markIdeal.mp (hWle hs))
        refine ⟨W, hWm, hFW, hsepW, hWspec.1, hWle, hγreg.2, ⟨(F, Q_PR), hQPR_pair, ?_⟩, hcont⟩
        rw [intersectionIdeal, Ideal.span_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact hFW
        · rw [Set.mem_singleton_iff.mp hx']; exact hQPRW)
  -- 5. `Γ_enx` via `bkk_4cut_gen_5D_enext_cov` (`noS2 = false`)!
  have henx_sub : Γ_enx ⊆ Γ := (Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans (hrem_sub.trans hsub)
  have hen_card : Γ_enx.card ≤
      mainSharedCostEnx c0 c1 c2 c_out c4E l1 lZ +
      (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) := by
    have h1 := bkk_4cut_gen_5D_enext_cov (hm.mono henx_sub)
      F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge hF_pf
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1))
      Q₁ hproper₁ (q₁ := ⟨c1.1, c1.2.1, (shape Q₁).t⟩) hc1_pos hc1_ch ⟨hQ₁b, hQ₁j, le_rfl⟩
      hc1_bcap hc1_jcap hl1 false
      (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1)
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2)
      c_out hch_out hc_out_t0 hc_out_pos1 hc_out_b hc_out_j (lZ := lZ) (by omega)
      (by omega : 2 * max l1 lZ ≤ 1000) (AllQ1 \ S_good)
      (fun W hWm _ _ => by
        have hWmin := Ideal.mem_minimalPrimesFinset.mp hWm
        have hle1 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper₁).1 W hWmin).2.2
        have hle2 : (shape F).b * (shape Q₁).b < K1.p :=
          (Nat.mul_le_mul hF_pf.1 hQ₁b).trans_lt hprod_lt
        exact K1_13_6_3_1_1.proof F Q₁ W hWmin (hle1.trans_lt (by exact_mod_cast hle2)))
      (by simp)
      (fun γ hγ => by
        have hγs := Finset.mem_sdiff.mp hγ
        have hγreg := Finset.mem_filter.mp hγs.1
        have hγF := hrem_sub hγreg.1
        have hnotK := (Finset.mem_sdiff.mp hγreg.1).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F Q₁ ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']
            exact K1_13_6_1.mem_markIdeal.mpr (Koala6978.Jet4.Subcase2b5D.atJet_eq_zero_of_orderAt_5d (hQ₁ord γ hγF hγreg.2) hl1)
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWAll : W ∈ AllQ1 := Ideal.mem_minimalPrimesFinset.mpr hWm
        have hWrem : W ∈ S_rem := Finset.mem_sdiff.mpr ⟨hWAll, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_right _ hk, hWle⟩)⟩
        have hInv : Invariant F W := by
          by_contra hni
          exact hγs.2 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγs.1, W, Finset.mem_filter.mpr ⟨hWrem, hni⟩, hWle⟩)))
        have hPR : addPr = false ∨ toGeneric Q_PR ∈ W := by
          by_cases hadd : addPr = true
          · by_cases hmem : toGeneric Q_PR ∈ W
            · exact Or.inr hmem
            · exfalso; exact hγs.2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hγs.1, W, Finset.mem_filter.mpr ⟨hWrem, hInv, hadd, hmem⟩, hWle⟩)))
          · exact Or.inl (Bool.eq_false_iff.mpr hadd)
        have hWgood : W ∈ S_good := Finset.mem_filter.mpr ⟨hWrem, hInv, hPR⟩
        exact ⟨W, hWAll, fun h => (Finset.mem_sdiff.mp h).2 hWgood, hWle⟩)
      (fun _ => F)
      (fun W hWm hnot ⟨γ₀, hγ₀, hWle₀⟩ => by
        have hWgood : W ∈ S_good := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        have hγ₀s := Finset.mem_sdiff.mp hγ₀
        have hγ₀reg := Finset.mem_filter.mp hγ₀s.1
        have hsepW : toGeneric (separant F) ∉ W := fun hs => hγ₀reg.2 (K1_13_6_1.mem_markIdeal.mp (hWle₀ hs))
        have hmem_not : toGeneric (K1_13_6.membershipTest F) ∉ W := fun hm' => by
          have hmc : γ₀ ∈ Γ_cont := Finset.mem_filter.mpr ⟨hγ₀s.1, W, hWgood, hWle₀, Or.inl hm'⟩
          exact hγ₀s.2 (Finset.mem_union_right _ hmc)
        refine ⟨hF_pf, (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
          hsepW, (Finset.mem_filter.mp hWgood).2.1, hmem_not,
          fun γ hγ _ => ⟨hon γ (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1),
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2⟩,
          fun C4 hC4m hC4inv γ hγ hC4le =>
            (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, W, hWgood,
                (le_sup_left.trans hC4m.le).trans hC4le, Or.inr ⟨C4, hmem_not, hC4m, hC4inv, hC4le⟩⟩))⟩)
      (fun W hWm hnot _ _ => by
        have hWgood : W ∈ S_good := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
        have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hWgood).1).2 (Finset.mem_filter.mpr ⟨hWm, hk⟩)
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨Q_Z, hQb1, hQb2, hQnot,
          fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1))⟩)
    dsimp only [p_f] at h1
    rw [hc1_eq] at h1
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_eq_true_eq] using h1
  -- Combine all 5 pieces!
  have hcov : Γ_rem ⊆ Γ_sing ∪ (Γ_ni ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx) := fun γ hγ => by
    by_cases hs : atJet (separant F) (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    · have hr : γ ∈ Γ_reg := Finset.mem_filter.mpr ⟨hγ, hs⟩
      by_cases hu : γ ∈ Γ_ni ∪ Γ_pr ∪ Γ_cont
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hu)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hu⟩))
  have hS_card : S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * c1.1 := by
    have h1 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper_sep)
    have h2 := (Finset.card_le_card (Finset.filter_subset (fun W => IsGeoKeptSurface B_out W) _)).trans
      (minPrimes_card_le_mul_b hF ht1 hproper₁)
    have hsep_b : (shape (separant F)).b ≤ (shape F).b := by
      have := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1
      exact this.trans (Nat.sub_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hsep_b)) (h2.trans (Nat.mul_le_mul_left _ hQ₁b)))
  refine ⟨Γ_keep, S_keep, Finset.filter_subset _ _, hS_card, ?_, ?_, fun γ hγ => (Finset.mem_filter.mp hγ).2⟩
  · have htot1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have htot2 := Finset.card_union_le (Γ_ni ∪ Γ_pr ∪ Γ_cont) Γ_enx
    have htot3 := Finset.card_union_le (Γ_ni ∪ Γ_pr) Γ_cont
    have htot4 := Finset.card_union_le Γ_ni Γ_pr
    have hsum : Γ_rem.card ≤ Γ_enx.card + Γ_ni.card + Γ_pr.card + Γ_cont.card + Γ_sing.card := by omega
    unfold g230EnxSoundCost
    dsimp only [pb, bf, jf, c0, c2, c3p, c4E, c4B] at hen_card hni_card hpr_card hcont_card hsing_card ⊢
    exact hsum.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hen_card hni_card) hpr_card) hcont_card) hsing_card)
  · intro W hW
    rcases Finset.mem_union.mp hW with hWs | hWq
    · have hWf := Finset.mem_filter.mp hWs
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hmin, hWf.2⟩
    · have hWf := Finset.mem_filter.mp hWq
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hmin, hWf.2⟩

/-! ### Section 5: Tile Dispatchers (`P8k60`, `PR0`, `Pers24B \ PR0`, `G_230 \ Pers24B`) -/

theorem exists_cut_of_bank_weff1 {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hBsh : B.shift = 0)
    {F : Row 4} (hF_gen : Irreducible (toGen F))
    {b0 j0 t0 l1 : ℕ} (hl1 : 1 ≤ l1)
    (hb : b0 ≤ (shape F).b) (hj : j0 ≤ (shape F).j) (ht : t0 ≤ (shape F).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount B.layerNeed 1 l1 = true) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1 := by
  have hsh := shape4_toGen F
  have hchk' : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount
      (B.layerNeed - B.shift * B.symCount) 1 l1 = true := by
    rw [hBsh, zero_mul, Nat.sub_zero]; exact hchk
  obtain ⟨_, _, Q', _, _, _, hQ'box, _, hF_ndvd, hQ'ord, _, _, _⟩ :=
    exists_bank_cut_Weff B F hF_gen le_rfl hl1 (by rwa [hsh]) (by rwa [hsh]) (by rwa [hsh]) hchk'
  refine ⟨Q', hF_ndvd, hQ'box.1, hQ'box.2.1, fun γ hγ hsep => ?_⟩
  have h1 := hQ'ord γ hγ (not_orderAt_two_of_separant_ne_zero hsep)
  rwa [hBsh, zero_add] at h1

theorem exists_cut_of_not_kept_bank {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hF_gen : Irreducible (toGen F))
    (hnot : ¬ IsKeptFactor B (toGen F)) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1) := by
  obtain ⟨_, _, Q', _, _, _, hQ'box, hndvd, hQ'ord, _, _⟩ :=
    exists_bank_cut_of_not_kept B F hF_gen hnot
  exact ⟨Q', fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩, hQ'box.1, hQ'box.2.1, hQ'ord⟩

theorem exists_cut_of_not_kept_bank_shrunk {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hF_gen : Irreducible (toGen F))
    (hall : ∀ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, ∀ P ∈ B.U r, toGen F ∣ P)
    (hnot : ¬ IsKeptFactor B (toGen F)) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b - (shape F).b ∧ (shape Q₁).j ≤ B.box.j - (shape F).j ∧
      InBox (shape Q₁) B.box ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1) := by
  obtain ⟨r, k, Q', hr, _, hQ0, hQ'box, hndvd, hQ'ord, _, ⟨u, hu0, huU⟩⟩ :=
    exists_bank_cut_of_not_kept B F hF_gen hnot
  have hdvd_u : toGen F ∣ u • toGen (F ^ k * Q') := hall r hr _ huU
  have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
  have hdvd_prod : toGen F ∣ toGen (F ^ k * Q') := by
    have h1 : u • toGen (F ^ k * Q') = MvPolynomial.C u * toGen (F ^ k * Q') := by
      rw [MvPolynomial.C_mul']
    rw [h1] at hdvd_u; exact hCu.dvd_mul_left.mp hdvd_u
  have hk1 : 1 ≤ k := by
    by_contra hk0; push Not at hk0
    have hke : k = 0 := by omega
    rw [hke, pow_zero, one_mul] at hdvd_prod
    exact hndvd hdvd_prod
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hsupp_P : (u • toGen (F ^ k * Q')).support ⊆ B.cols := B.hsupp r hr1 _ huU
  have hsupp_eq : (toGen (F ^ k * Q')).support = (u • toGen (F ^ k * Q')).support := by
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul, mul_ne_zero_iff,
      hu0, ne_eq, not_false_eq_true, true_and]
  have hprod_box : InBox (shape (F ^ k * Q')) B.box := by
    have h1 : (F ^ k * Q').support = (toGen (F ^ k * Q')).support := by
      ext m; simp only [MvPolynomial.mem_support_iff, toGen, MvPolynomial.coeff_map, ne_eq,
        map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
    exact Koala6978.Jet4.Subcase2bRow4.inBox_of_support_subset_cols B (h1.symm ▸ hsupp_eq.symm ▸ hsupp_P)
  have hQ'gen0 : toGen Q' ≠ 0 := fun h => hQ0 (toGen_injective_core (h.trans (map_zero _).symm))
  have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero k hF_gen.ne_zero) hQ'gen0
  have hpow_le : (shape4 (toGen F)).b ≤ (shape4 (toGen F ^ k)).b ∧ (shape4 (toGen F)).j ≤ (shape4 (toGen F ^ k)).j := by
    have hsp := pow_succ (toGen F) (k - 1)
    have hkeq : k - 1 + 1 = k := by omega
    rw [hkeq] at hsp
    have hm2 := shape4_mul_eq (k := GenericField) (pow_ne_zero (k - 1) hF_gen.ne_zero) hF_gen.ne_zero
    rw [← hsp] at hm2; exact ⟨by omega, by omega⟩
  rw [← map_pow, ← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
  rw [← map_pow, shape4_toGen, shape4_toGen] at hpow_le
  have hpb := hprod_box.1; have hpj := hprod_box.2.1
  rcases hmul with ⟨hmb, hmj, _⟩
  exact ⟨Q', fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩, by omega, by omega, hQ'box, hQ'ord⟩

theorem exists_cut_of_rg_weff1_tw {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hBsh : B.shift = 0)
    (rg : ∀ r ∈ Finset.Icc 1 B.maxOrder, Fin (B.d r) → Row 4)
    (hspan : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg r hr i))) = B.U r)
    (hrg_props : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder) (i : Fin (B.d r)),
      rg r hr i ≠ 0 ∧ InBox (shape (rg r hr i)) B.box ∧ K1_13.TrueWeightLE (rg r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg r hr i) (extend (s γ)) r)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    {b0 j0 t0 l1 : ℕ} (hl1 : 1 ≤ l1)
    (hb : b0 ≤ (shape F).b) (hj : j0 ≤ (shape F).j) (ht : t0 ≤ (shape F).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount B.layerNeed 1 l1 = true) :
    ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ B.box.b ∧ (shape Q₁).j ≤ B.box.j ∧
      K1_13.TrueWeightLE Q₁ 2000000000 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1 := by
  have hsh := shape4_toGen F
  have hchk' : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b0 j0 t0 B.symCount
      (B.layerNeed - B.shift * B.symCount) 1 l1 = true := by
    rw [hBsh, zero_mul, Nat.sub_zero]; exact hchk
  obtain ⟨r, k, Q', hr, hrReq, _, _, hndvd, _, _, _, ⟨u, hu0, huU⟩, _⟩ :=
    exists_bank_cut_Weff B F hF_gen le_rfl hl1 (by rwa [hsh]) (by rwa [hsh]) (by rwa [hsh]) hchk'
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hnot_k1 : ¬ toGen F ^ (k + 1) ∣ u • toGen (F ^ k * Q') := by
    intro hd
    have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    have h1 : u • toGen (F ^ k * Q') = MvPolynomial.C u * (toGen F ^ k * toGen Q') := by
      rw [MvPolynomial.C_mul', map_mul, map_pow]
    rw [h1] at hd
    have hd2 : toGen F ^ (k + 1) ∣ toGen F ^ k * toGen Q' := hCu.dvd_mul_left.mp hd
    rw [pow_succ] at hd2
    exact hndvd ((mul_dvd_mul_iff_left (pow_ne_zero k hF_gen.ne_zero)).mp hd2)
  have hex_i : ∃ i : Fin (B.d r), ¬ toGen F ^ (k + 1) ∣ toGen (rg r hr1 i) := by
    by_contra hall; push Not at hall
    rw [← hspan r hr1] at huU
    have hd_all : ∀ P ∈ Submodule.span GenericField (Set.range (fun i => toGen (rg r hr1 i))), toGen F ^ (k + 1) ∣ P := fun P hP =>
      Submodule.span_induction (p := fun q _ => toGen F ^ (k + 1) ∣ q)
        (fun _ hx => by obtain ⟨i, rfl⟩ := hx; exact hall i)
        (dvd_zero _)
        (fun _ _ _ _ ih1 ih2 => dvd_add ih1 ih2)
        (fun a _ _ ih => by rw [← MvPolynomial.C_mul']; exact dvd_mul_of_dvd_right ih _) hP
    exact hnot_k1 (hd_all _ huU)
  obtain ⟨i, hi_ndvd⟩ := hex_i
  have hsp := hrg_props r hr1 i
  obtain ⟨k', Q₁, hmul_eq, hQ₁_ndvd⟩ :=
    Koala6978.Jet4.Subcase2bRoute.exists_pow_mul_not_dvd_row4 hF ht1 hsp.1
  have hQ₁0 : Q₁ ≠ 0 := fun h0 => hsp.1 (by rw [hmul_eq, h0, mul_zero])
  have hk'_le : k' ≤ k := by
    by_contra hgt; push Not at hgt
    exact hi_ndvd (by rw [hmul_eq, map_mul, map_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have hF0 : F ≠ 0 := hF.ne_zero
  have hQ₁box : InBox (shape Q₁) B.box := by
    have hm := shape4_mul_eq (k := GenericField) (pow_ne_zero k' hF_gen.ne_zero)
      (fun h => hQ₁0 (toGen_injective_core (h.trans (map_zero _).symm)))
    rw [← map_pow, ← map_mul, ← hmul_eq, shape4_toGen, shape4_toGen, shape4_toGen] at hm
    have h1 := hsp.2.1.1; have h2 := hsp.2.1.2.1; have h3 := hsp.2.1.2.2
    rcases hm with ⟨hmb, hmj, hmt⟩
    exact ⟨by omega, by omega, by omega⟩
  have hQ₁_tw : K1_13.TrueWeightLE Q₁ 2000000000 :=
    Koala6978.Jet4.Subcase2b5D.trueWeight_of_dvd hsp.1 (mul_comm Q₁ (F ^ k') ▸ hmul_eq) hsp.2.2.1
  have hr_ge : k + l1 ≤ r := by
    have h1 := Koala6978.Jet4.Subcase2bBoxUb.rReq_ge (M := 1) (W_eff := l1) (k := k) (m := 1) le_rfl le_rfl
    rw [hBsh, Nat.sub_zero] at hrReq; omega
  refine ⟨Q₁, hQ₁_ndvd, hQ₁box.1, hQ₁box.2.1, hQ₁_tw,
    fun γ hγ hsep => ?_⟩
  have hord_R := hsp.2.2.2 γ hγ
  rw [hmul_eq] at hord_R
  have hord_F2 : ¬ OrderAt F (extend (s γ)) 2 := not_orderAt_two_of_separant_ne_zero hsep
  have hord_Q := Koala6978.Jet4.Subcase2bSing.orderAt_div_pow_ge (M := 1) hord_R hord_F2
  exact fun m hm => (by omega : l1 ≤ r - 1 * k').trans (hord_Q m hm)

private theorem exists_p8k60_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj20 : j ≤ 20) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ p8k60MaxB j) :
    ∃ T ∈ p8k60Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp p8k60Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_pr0_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj9 : j ≤ 9) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ pr0Sh0MaxB j) :
    ∃ T ∈ persPr0Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp persPr0Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_pnp_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hpers : isPers24BShape2b b j t = true) :
    ∃ T ∈ persNotPr0Tiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have hp := hpers
  unfold isPers24BShape2b at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hj3 : 3 ≤ j := by omega
  have hj10 : j ≤ 10 := hp.1.2
  have hb38 : b ≤ 38 := by
    have hmb : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j ≤ 38 := by
      have hc : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hp.2.trans hmb
  have h1 := List.all_eq_true.mp persNotPr0Tiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega, hpers,
    Bool.not_true, Bool.false_or] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

private theorem exists_np_tile {b j t : ℕ} (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j)
    (hj3 : 3 ≤ j) (hj31 : j ≤ 31) (hb_lo : max 1 ((j - t + 1) / 2) ≤ b) (hb_hi : b ≤ g230Sh0MaxB j)
    (hnp : isPers24BShape2b b j t = false) :
    ∃ T ∈ g230NpTiles, T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1 := by
  have h1 := List.all_eq_true.mp g230NpTiles_cover (j - 3) (List.mem_range.mpr (by omega))
  simp only [show j - 3 + 3 = j by omega] at h1
  have h2 := List.all_eq_true.mp h1 (t - 1) (List.mem_range.mpr (by omega))
  simp only [show t - 1 + 1 = t by omega] at h2
  have h3 := List.all_eq_true.mp h2 (b - max 1 ((j - t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show b - max 1 ((j - t + 1) / 2) + max 1 ((j - t + 1) / 2) = b by omega, hnp,
    Bool.false_or] at h3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp h3
  exact ⟨T, hTm, by simpa only [decide_eq_true_eq] using hTb⟩

theorem g230_dispatch_p8k60 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 B_8K30 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 153000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_p8k60_tile ht1 h3t hsh60.1 hsh60.2.1 (by omega) hsh60.2.2
  have hchk := List.all_eq_true.mp p8k60Tiles_all_ok T hTm
  unfold checkP8k60Tile at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTb_cap : T.b1 ≤ 120 := by
    have : T.b1 ≤ 67 := by
      have h1 : p8k60Tiles.all (fun t => decide (t.b1 ≤ 67 ∧ t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
      exact (by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm : T.b1 ≤ 67 ∧ _).1
    omega
  have hTj_cap : T.j1 ≤ 35 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p8k60Tiles.all (fun t => decide (t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    have h2 : T.j1 ≤ 20 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
    omega
  have hw_mono : T.b0 + 7 * T.j0 ≤ (shape F).b + 7 * (shape F).j := by omega
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by
        have := hchk.1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho
      exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj
      exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 31)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (hTb_cap.trans (by decide)) (hTj_cap.1.trans (by decide)) hTj_cap.2.1 hTj_cap.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.1.2.trans (Nat.mul_le_mul_left _ hw_mono)), hS, hcov⟩

theorem g230_dispatch_pr0 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K200 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h200_box : B_24K200.box = ⟨32160, 13920, 4320⟩) (h200_sh : B_24K200.shift = 200)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot200 : ¬ IsKeptFactor B_24K200 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 389000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_pr0_tile ht1 h3t hshPR.1 hshPR.2.1 (by omega) hshPR.2.2.2.1
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      389000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp persPr0Tiles_all_ok T hTm
    unfold checkPr0Tile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 33 ∧ T.j1 ≤ 9 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persPr0Tiles.all (fun t => decide (t.b1 ≤ 33 ∧ t.j1 ≤ 9 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K200 hF_gen hnot200
  rw [h200_box] at hQb hQj; dsimp only at hQb hQj; rw [h200_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 201) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hSc' : S_keep.card ≤ 1500000 := by
    have hFb : (shape F).b ≤ 33 := hb1T.trans hTspec.1
    calc S_keep.card ≤ (shape F).b * (shape F).b + (shape F).b * 32160 := hSc
      _ ≤ 33 * 33 + 33 * 32160 := Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)
      _ ≤ 1500000 := by decide
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R1 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 124000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok1 := hchk.1.1
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r1l := by
    by_cases hm0 : T.r1m = 0
    · have hl1_eq : T.r1l = 1 := by have := hok1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l = true := by
        have := hok1.1.2; simp [show (T.r1m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.r1l) (lZ := 31)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hok1.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K0 B_8K60 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot60 : ¬ IsKeptFactor B_8K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok2 := hchk.1.2
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.r2l = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.r2l ≤ 61 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.r2m = 0
  · have hbr := hok2.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.r2m = 1
    · have hbr := hok2.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.r2m = 2
      · have hbr := hok2.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hok2.2
        simp only [show (T.r2m == 0) = false from beq_false_of_ne hm0,
          show (T.r2m == 1) = false from beq_false_of_ne hm1,
          show (T.r2m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_pnp_R3 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K0 B_24K60 B_24K1 : Bank4Data Γ s)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1408000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ := exists_pnp_tile ht1 h3t (by omega) hpers
  have hchk := List.all_eq_true.mp persNotPr0Tiles_all_ok T hTm
  unfold checkPersNotPr0Tile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hok3 := hchk.2
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : persNotPr0Tiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 32160 ∧ (shape Q₁).j ≤ 13920 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r3l := by
    rcases hok3.1.2 with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hok3.1.1.1 hb0 hj0 ht0
        (by simp only [h0_box, h0_sym, h0_need]; exact hw)
      rw [h0_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 38 := hb1T.trans hTspec.1
  by_cases hm1 : T.r3m = 1
  · have hbr := hok3.2; simp only [hm1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok3.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hok3.2; simp only [show (T.r3m == 1) = false from beq_false_of_ne hm1,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok3.1.1.1 hok3.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R1 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 157000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_8K30 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok1 := hchk.1.1
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r1l := by
    by_cases hm0 : T.r1m = 0
    · have hl1_eq : T.r1l = 1 := by have := hok1.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r1l = true := by
        have := hok1.1.2; simp [show (T.r1m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok1.1.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.r1l) (lZ := 31)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok1.1.1.1
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hok1.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K60 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot60 : ¬ IsKeptFactor B_8K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hok2 := hchk.1.2
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.r2l = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.r2l ≤ 61 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r2l := by
    rcases h with h61 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K60 hF_gen hnot60
      rw [h60_box] at hb hj; dsimp only at hb hj; rw [h60_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h61.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok2.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.r2m = 0
  · have hbr := hok2.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.r2m = 1
    · have hbr := hok2.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok2.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.r2m = 2
      · have hbr := hok2.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hok2.2
        simp only [show (T.r2m == 0) = false from beq_false_of_ne hm0,
          show (T.r2m == 1) = false from beq_false_of_ne hm1,
          show (T.r2m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r2l) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok2.1.1 hok2.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_np_R3 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K0 B_8K30 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot30 : ¬ IsKeptFactor B_8K30 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  obtain ⟨T, hTm, hb0, hb1T, hj0, hj1T, ht0, ht1T⟩ :=
    exists_np_tile ht1 h3t hsh230.1 hsh230.2.1 (by omega) hsh230.2.2.2.1 hnp
  have hchk := List.all_eq_true.mp g230NpTiles_all_ok T hTm
  unfold checkNpTile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hok3 := hchk.2
  have hTspec : T.b1 ≤ 110 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : g230NpTiles.all (fun t => decide (t.b1 ≤ 110 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.r3l := by
    rcases hok3.1.2 with h31 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
      rw [h30_box] at hb hj; dsimp only at hb hj; rw [h30_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h31.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hok3.1.1.1 hb0 hj0 ht0
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 110 := hb1T.trans hTspec.1
  by_cases hm1 : T.r3m = 1
  · have hbr := hok3.2; simp only [hm1, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hok3.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hok3.2; simp only [show (T.r3m == 1) = false from beq_false_of_ne hm1,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.r3l) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hok3.1.1.1 hok3.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hb1T, hj1T, ht1T⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

end
end Koala6978.Jet4.Subcase2bAncillaryCore

end

-- merged module: Jet4_Subcase2bAncillaryDefsE
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bAncillaryDefsF
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# Shrunk `c230` Mode-0 Decision-Tree Certificates (`Jet4_Subcase2bAncillaryDefsF`)
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

inductive ShrunkM0Tree where
  | empty
  | leaf
  | splitB (mid : ℕ) (lo hi : ShrunkM0Tree)
  | splitJ (mid : ℕ) (lo hi : ShrunkM0Tree)
  | splitT (mid : ℕ) (lo hi : ShrunkM0Tree)

def checkShrunkM0Tree (c_out : Koala6978.Jet4.Case2C.BJHCap) (lZ rate : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ShrunkM0Tree → Bool
  | b0, b1, j0, j1, t0, t1, .empty =>
    let tj0 := max j0 (3 * t0)
    let tt1 := min t1 (j1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    decide (j1 < tj0 ∨ tt1 < t0 ∨ b1 < tb0)
  | b0, b1, j0, j1, t0, t1, .leaf =>
    let tj0 := max j0 (3 * t0)
    let tt1 := min t1 (j1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    let c1b := max (max 1 (308 - tb0)) (max 1 (129 - tj0))
    let c1j := max 1 (129 - tj0)
    decide (1 ≤ tt1 ∧ 3 * tt1 ≤ j1 ∧
      g230BvpOutCost b1 j1 tt1 (c1b, c1j, 0) 1 c_out lZ c_out lZ ≤ rate * 1000000000 * (tb0 + 7 * tj0))
  | b0, b1, j0, j1, t0, t1, .splitB mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 (min b1 mid) j0 j1 t0 t1 lo &&
    checkShrunkM0Tree c_out lZ rate (max b0 (mid + 1)) b1 j0 j1 t0 t1 hi
  | b0, b1, j0, j1, t0, t1, .splitJ mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 (min j1 mid) t0 t1 lo &&
    checkShrunkM0Tree c_out lZ rate b0 b1 (max j0 (mid + 1)) j1 t0 t1 hi
  | b0, b1, j0, j1, t0, t1, .splitT mid lo hi =>
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 t0 (min t1 mid) lo &&
    checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 (max t0 (mid + 1)) t1 hi

theorem checkShrunkM0Tree_sound {c_out : Koala6978.Jet4.Case2C.BJHCap} {lZ rate : ℕ} (tr : ShrunkM0Tree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkShrunkM0Tree c_out lZ rate b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ tb0 tb1 tj0 tj1 tt1,
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t ≤ tt1 ∧
          tb1 ≤ b1 ∧ tj1 ≤ j1 ∧ 1 ≤ tt1 ∧ 3 * tt1 ≤ tj1 ∧
          g230BvpOutCost tb1 tj1 tt1 (max (max 1 (308 - tb0)) (max 1 (129 - tj0)), max 1 (129 - tj0), 0) 1 c_out lZ c_out lZ ≤
            rate * 1000000000 * (tb0 + 7 * tj0) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [decide_eq_true_eq] at hchk; omega
  | leaf =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [decide_eq_true_eq] at hchk
    set tj0 := max j0 (3 * t0)
    set tt1 := min t1 (j1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    exact ⟨tb0, b1, tj0, j1, tt1, by omega, hb1, by omega, hj1, by omega, le_rfl, le_rfl, hchk.1, hchk.2.1, hchk.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 (by omega) hj0 hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b (by omega) hb1 hj0 hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 hb1 hj0 (by omega) ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, by omega, h.2.2.2.2.2.2.2⟩
    · obtain ⟨tb0, tb1, tj0, tj1, tt1, h⟩ := ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hb0 hb1 (by omega) hj1 ht0 ht1'
      exact ⟨tb0, tb1, tj0, tj1, tt1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkShrunkM0Tree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hb0 hb1 hj0 hj1 ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hb0 hb1 hj0 hj1 (by omega) ht1'

def r1m0Tree : ShrunkM0Tree := (.splitJ 43 (.splitB 141 (.splitJ 23 (.splitB 71 (.splitJ 13 (.splitB 36 .leaf .leaf) .leaf) (.splitJ 13 .leaf .leaf)) (.splitB 73 .leaf .leaf)) (.splitJ 23 (.splitJ 13 .leaf .leaf) (.splitB 211 (.splitJ 33 .leaf .leaf) (.splitJ 33 .leaf .leaf)))) (.splitJ 63 (.splitB 146 (.splitB 79 .leaf (.splitJ 53 .leaf .leaf)) (.splitB 214 (.splitJ 53 .leaf .leaf) (.splitJ 53 .leaf (.splitB 248 .leaf .leaf)))) (.splitB 150 (.splitJ 73 (.splitB 85 .leaf .leaf) (.splitB 87 .leaf .leaf)) (.splitJ 73 (.splitB 216 (.splitB 183 .leaf .leaf) (.splitB 249 (.splitJ 68 .leaf .leaf) (.splitJ 68 .leaf .leaf))) (.splitB 216 (.splitB 183 .leaf (.splitJ 78 .leaf .leaf)) (.splitB 249 (.splitJ 78 .leaf (.splitB 233 .leaf .leaf)) (.splitJ 78 (.splitB 265 .leaf .leaf) (.splitB 265 .leaf (.splitJ 81 .leaf .leaf)))))))))
def r2m0Tree : ShrunkM0Tree := (.splitJ 19 (.splitB 71 (.splitJ 11 (.splitB 36 (.splitJ 7 .leaf .leaf) .leaf) (.splitB 37 .leaf .leaf)) (.splitJ 11 .leaf (.splitB 106 .leaf .leaf))) (.splitB 72 (.splitJ 28 (.splitB 39 .leaf .leaf) (.splitB 40 .leaf (.splitJ 32 .leaf .leaf))) (.splitJ 28 (.splitB 107 (.splitJ 24 .leaf .leaf) (.splitJ 24 .leaf .leaf)) (.splitB 107 (.splitJ 32 .leaf (.splitB 90 .leaf .leaf)) (.splitJ 32 (.splitB 124 .leaf .leaf) (.splitB 124 (.splitJ 34 .leaf .leaf) (.splitJ 34 .leaf (.splitB 133 .leaf .leaf))))))))
def r3m0Tree : ShrunkM0Tree := (.splitB 37 (.splitJ 8 (.splitB 19 .leaf .leaf) (.splitB 20 .leaf .leaf)) (.splitJ 8 (.splitB 55 .leaf .leaf) (.splitB 55 .leaf (.splitJ 11 .leaf .leaf))))

theorem r1m0Tree_ok : checkShrunkM0Tree (10667, 4667, 0) 31 124 1 281 3 83 1 27 r1m0Tree = true := by decide +kernel
theorem r2m0Tree_ok : checkShrunkM0Tree (32160, 13920, 0) 23 219 1 141 3 36 1 12 r2m0Tree = true := by decide +kernel
theorem r3m0Tree_ok : checkShrunkM0Tree (32160, 13920, 0) 2 1273 1 73 3 13 1 4 r3m0Tree = true := by decide +kernel

end Koala6978.Jet4.Subcase2bAncillaryDefs

end

-- merged module: Jet4_Subcase2bAncillaryCore2
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# Auxiliary 69.76 Dispatchers (`Jet4_Subcase2bAncillaryCore2`)

Provides:
1. `isPers24B_of_kept_24K22`: every `t ≥ 1` `24K@22`-kept factor is `Pers24B` & `24K@60`-kept (hence in `T1`).
2. `kept_p8k30_factor_shape` & `kept_p8k30_prod_w17_le` (`≤ 97`).
3. `g230_dispatch_k200`: `PR0 \ T1 → T_24K1` at `l1 = 61` (`≤ 1,273 B * W17`, pure BVP, `S_keep.card ≤ 1,500,000`).
4. `g230_dispatch_p30_to22` (`≤ 459 B * W17` → `T_24K22`), `g230_dispatch_p30_R3_np` (`G_230`, `≤ 1,658 B * W17`),
   `g230_dispatch_p30_R3_ng` (`¬ G_230`, `≤ 1,273 B * W17`, zero `BadPairs`).
5. `g230_dispatch_p60_R2` (`G_230`, `≤ 340 B * W17`), `g230_dispatch_p60_R2_ng` (`¬ G_230`, `≤ 219 B * W17`, zero `BadPairs`).
6. `anchor66_row4_ng_bound_76` (`≤ 32 B * W17`), `anchor66_row4_g230_pers_bound_76` (`≤ 56 B * W17`),
   `anchor66_row4_g230_np_bound_76` (`≤ 155 B * W17`).
-/

namespace Koala6978.Jet4.Subcase2bAncillaryCore2

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff
  not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncillaryDefs
open Koala6978.Jet4.Subcase2bAncillaryCore
open scoped BigOperators Classical

/-! ### Section 1: `24K@22 → Pers24B` & `Pers_8K30` Envelope (`≤ 97`) -/

theorem isPers24B_of_kept_24K22 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K60 : Bank4Data Γ s)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sym : B_24K22.symCount = symCount24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22.shift = 22)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K22.U r)
    (h_same_max : B_24K60.maxOrder = B_24K22.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept22 : IsKeptFactor B_24K22 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := 1) (j := 11) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact k24_22_j11_kill) hkept22
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_22_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact hchk) hkept22
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept22 r hr22 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K22.shift)).trans hd

theorem kept_p8k30_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 30)
    {P : GenJets} (hP0 : P ≠ 0) (hb1 : 1 ≤ (shape4 P).b) (hkept : IsKeptFactor B P) :
    linWeight 1 7 0 (shape4 P) ≤ 97 ∧
    (1 ≤ (shape4 P).t → 3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 13 ∧ (shape4 P).b ≤ p8k30MaxB (shape4 P).j) := by
  by_cases ht1 : 1 ≤ (shape4 P).t
  · have h3t := shape4_three_t_le_j P
    have hj3 : 3 ≤ (shape4 P).j := by omega
    have hj13 : (shape4 P).j ≤ 13 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 14) (t := 1) hb1 (by omega) ht1
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k30_j14_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k30MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      have hchk := List.all_eq_true.mp p8k30_maxB_ok ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
      simp only [show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hchk
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k30MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
        (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact hchk) hkept
    have hw := List.all_eq_true.mp p8k30_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
    exact ⟨by unfold linWeight; omega, fun _ => ⟨hj3, hj13, hb_le⟩⟩
  · have hj13 : (shape4 P).j ≤ 13 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 14) (t := 0) hb1 (by omega) (Nat.zero_le _)
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k30_t0_j14_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k30T0MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      have hchk := List.all_eq_true.mp p8k30_t0_maxB_ok (shape4 P).j (List.mem_range.mpr (by omega))
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k30T0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 0)
        (by omega) le_rfl (Nat.zero_le _) (by simp only [hBb, hBs, hBn, hBsh]; exact hchk) hkept
    have hw := List.all_eq_true.mp p8k30_t0_w17_le (shape4 P).j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hw
    exact ⟨by unfold linWeight; omega, fun h => absurd h ht1⟩

theorem kept_p8k30_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 30)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 97 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
      have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
      rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
    have hprod_sh : ∀ ls : List (Row 4), (∀ G ∈ ls, Irreducible (toGen G)) →
        (ls.map toGen).prod ≠ 0 ∧
        (shape4 (ls.map toGen).prod).b = (ls.map fun G => (shape G).b).sum ∧
        (shape4 (ls.map toGen).prod).j = (ls.map fun G => (shape G).j).sum := by
      intro ls; induction ls with
      | nil => intro _; simp [hshape4_one]
      | cons G rest ih =>
        intro hi
        have hG := hi G List.mem_cons_self
        obtain ⟨hr0, hrb, hrj⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hm := shape4_mul_eq hG.ne_zero hr0; rw [shape4_toGen] at hm
        exact ⟨mul_ne_zero hG.ne_zero hr0, by omega, by omega⟩
    obtain ⟨hP0, hPb, hPj⟩ := hprod_sh (F :: tl) hirr
    have hFb1 : 1 ≤ (shape F).b := by
      by_contra h0; push Not at h0
      have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => (hirr F List.mem_cons_self).ne_zero (by rw [hC, h, map_zero])
      exact (hirr F List.mem_cons_self).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hb1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).b := by rw [hPb, List.map_cons, List.sum_cons]; omega
    have hres := (kept_p8k30_factor_shape B hBb hBs hBn hBsh hP0 hb1P hPkept).1
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

/-! ### Section 2: Dispatchers for `K_200`, `Pers_8K30`, & `P8k60 \ P8k30 R2` -/

theorem g230_dispatch_k200 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K60 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  have hcov_t := List.all_eq_true.mp k200Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      1273000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp k200Tiles_all_ok T hTm
    unfold checkK200Tile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 33 ∧ T.j1 ≤ 9 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : k200Tiles.all (fun t => decide (t.b1 ≤ 33 ∧ t.j1 ≤ 9 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
  rw [h60_box] at hQb hQj; dsimp only at hQb hQj; rw [h60_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 61) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hFb : (shape F).b ≤ 33 := hTb.2.1.trans hTspec.1
  have hSc' : S_keep.card ≤ 1500000 :=
    hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_to22 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 459000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30To22Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30To22Tiles_all_ok T hTm
  unfold checkP30To22Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30To22Tiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
    (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_R3_np {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 B_24K0 B_24K22 B_24K1 : Bank4Data Γ s)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot22 : ¬ IsKeptFactor B_24K22 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1658000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30R3NpTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30R3NpTiles_all_ok T hTm
  unfold checkP30R3NpTile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30R3NpTiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 32160 ∧ (shape Q₁).j ≤ 13920 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases hchk.1.2 with h23 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_24K22 hF_gen hnot22
      rw [h22_box] at hb hj; dsimp only at hb hj; rw [h22_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h23.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [h0_box, h0_sym, h0_need]; exact hw)
      rw [h0_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 43 := hTb.2.1.trans hTspec.1
  by_cases hm1 : T.m = 1
  · have hbr := hchk.2; rw [hm1] at hbr; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hchk.2; simp only [show (T.m == 1) = false from beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1.1 hchk.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_R3_ng {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K30 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30R3NgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      1273000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp p30R3NgTiles_all_ok T hTm
    unfold checkP30R3NgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30R3NgTiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (308, 129, 0)) (c_out := (32160, 13920, 0)) (l1 := 1) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hFb : (shape F).b ≤ 43 := hTb.2.1.trans hTspec.1
  have hSc' : S_keep.card ≤ 1500000 :=
    hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p60_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K0 B_8K60 B_8K30 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot30 : ¬ IsKeptFactor B_8K30 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 340000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  have hcov_t := List.all_eq_true.mp p60R2Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p60R2Tiles_all_ok T hTm
  unfold checkP60R2Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 67 ∧ T.j1 ≤ 20 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p60R2Tiles.all (fun t => decide (t.b1 ≤ 67 ∧ t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.l1 = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.l1 ≤ 31 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases h with h31 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
      rw [h30_box] at hb hj; dsimp only at hb hj; rw [h30_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h31.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hchk.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.m = 0
  · have hbr := hchk.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.m = 1
    · have hbr := hchk.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.m = 2
      · have hbr := hchk.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1 hchk.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hchk.2
        simp only [show (T.m == 0) = false from beq_false_of_ne hm0,
          show (T.m == 1) = false from beq_false_of_ne hm1,
          show (T.m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1 hchk.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p60_R2_ng {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K60 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  have hcov_t := List.all_eq_true.mp p60R2NgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤
      219000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp p60R2NgTiles_all_ok T hTm
    unfold checkP60R2NgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 67 ∧ T.j1 ≤ 20 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p60R2NgTiles.all (fun t => decide (t.b1 ≤ 67 ∧ t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
    (c1 := (308, 129, 0)) (c_out := (32160, 13920, 0)) (l1 := 1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

/-! ### Section 3: `Anchor66` `Row 4` Factor Handlers (`≤ 32` / `≤ 56` / `≤ 155 B/W17`) -/

theorem anchor66_row4_ng_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb88 : (shape F).b ≤ 88) (hj41 : (shape F).j ≤ 41)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 32000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hcov_t := List.all_eq_true.mp ancNgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (10667, 4667, 0) 61 (10667, 4667, 0) 61 ≤
      32000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp ancNgTiles_all_ok T hTm
    unfold checkAncNgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 88 ∧ T.j1 ≤ 41 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancNgTiles.all (fun t => decide (t.b1 ≤ 88 ∧ t.j1 ≤ 41 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (308, 129, 0)) (c_out := (10667, 4667, 0)) (l1 := 1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega)))

theorem anchor66_row4_g230_pers_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 56000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  unfold isPers24BShape2b at hpers; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
  have hcov_t := List.all_eq_true.mp ancGPersTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp ancGPersTiles_all_ok T hTm
  unfold checkAncGPersTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancGPersTiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega)))

theorem anchor66_row4_g230_np_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb88 : (shape F).b ≤ 88)
    (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 155000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  have hcov_t := List.all_eq_true.mp ancGNpTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp ancGNpTiles_all_ok T hTm
  unfold checkAncGNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 88 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancGNpTiles.all (fun t => decide (t.b1 ≤ 88 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega)))

/-! ### Section 4: `P8k30 → T_24K22` with `BadPairs`-Ready `Q_PR` & Shrunk Mode-0 Handlers -/

theorem g230_dispatch_p30_to22_badpair {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 B_PR0 B_24K22 : Bank4Data Γ s)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (rgPR : ∀ r ∈ Finset.Icc 1 B_PR0.maxOrder, Fin (B_PR0.d r) → Row 4)
    (hspanPR : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rgPR r hr i))) = B_PR0.U r)
    (hrgPR_props : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder) (i : Fin (B_PR0.d r)),
      rgPR r hr i ≠ 0 ∧ InBox (shape (rgPR r hr i)) B_PR0.box ∧ K1_13.TrueWeightLE (rgPR r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rgPR r hr i) (extend (s γ)) r)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (_hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (Q_PR0_def : Row 4) (hQ0_ndvd : ¬ F ∣ Q_PR0_def) (hQ0_box : InBox (shape Q_PR0_def) B_PR0.box)
    (hQ0_tw : K1_13.TrueWeightLE Q_PR0_def 2000000000)
    (hQ0_ord : ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR0_def (extend (s γ)) 1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Q_PR : Row 4) (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      ¬ F ∣ Q_PR ∧ (shape Q_PR).b ≤ 4024 ∧ K1_13.TrueWeightLE Q_PR 2000000000 ∧
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 459000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W ∧
        (K1_13_6.intersectionIdeal F (separant F) ≤ W ∨ K1_13_6.intersectionIdeal F Q_PR ≤ W)) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30To22Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30To22Tiles_all_ok T hTm
  unfold checkP30To22Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30To22Tiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQtw, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      K1_13.TrueWeightLE Q₁ 2000000000 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      rw [hPR_box] at hQ0_box
      exact ⟨Q_PR0_def, hQ0_ndvd, hQ0_box.1, hQ0_box.2.1, hQ0_tw, hl1_eq ▸ hQ0_ord⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, htw, ho⟩ := exists_cut_of_rg_weff1_tw B_PR0 hPR_sh rgPR hspanPR hrgPR_props
        hF hF_gen ht1 hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, htw, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76_pair hm hsub B_24K22
    (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Q₁, Γ_keep, S_keep, hprop₁, hQb, hQtw, hks, hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

private theorem shrunk_m0_generic_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_out : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    {c_out : Koala6978.Jet4.Case2C.BJHCap} {lZ rate bmax jmax tmax : ℕ}
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Koala6978.Jet4.Case2C.Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    (hbmax : bmax ≤ 308) (hjmax : jmax ≤ 129) (htmax : jmax / 3 ≤ tmax)
    (tr : ShrunkM0Tree)
    (htr_ok : checkShrunkM0Tree c_out lZ rate 1 bmax 3 jmax 1 tmax tr = true)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ bmax) (hj_le : (shape F).j ≤ jmax)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_out W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ rate * 1000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨tb0, tb1, tj0, tj1, tt1, htb0, htb1, htj0, htj1, htt1, htb1_le, htj1_le, htt1_1, h3tt1, hchk⟩ :=
    checkShrunkM0Tree_sound tr 1 bmax 3 jmax 1 tmax htr_ok
      (shape F).b (shape F).j (shape F).t ht1 h3t hjt (by omega) hb_le (by omega) hj_le ht1 (by omega)
  obtain ⟨Q₁, hprop₁, hQb, hQj, _, hQord⟩ := exists_cut_of_not_kept_bank_shrunk B_230 hF_gen (by rw [h230_sh]; exact hall230) hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  let c1b := max (max 1 (308 - tb0)) (max 1 (129 - tj0))
  let c1j := max 1 (129 - tj0)
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_out
    (c1 := (c1b, c1j, 0)) (c_out := c_out) (l1 := 1) (lZ := lZ)
    rfl (le_max_right _ _) ⟨by dsimp only [c1b]; omega, by dsimp only [c1j]; omega⟩ (by dsimp only [c1b]; omega) le_rfl
    hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hBout_sh
    hF hprop₁ (by dsimp only [c1b]; omega) (by dsimp only [c1j]; omega) (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := tb1) (j1 := tj1) (t1 := tt1) ⟨htb1, htj1, htt1⟩ ht1 (by omega) (by omega) htt1_1 h3tt1 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot_out γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega)))

theorem shrunk_m0_R1_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 281) (hj_le : (shape F).j ≤ 83)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot30 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 124000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_8K30 h230_box h230_sh (c_out := (10667, 4667, 0)) (lZ := 31) (rate := 124) (bmax := 281) (jmax := 83) (tmax := 27)
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    (by decide) (by decide) (by decide) r1m0Tree r1m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot30

theorem shrunk_m0_R2_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 141) (hj_le : (shape F).j ≤ 36)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot22 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_24K22 h230_box h230_sh (c_out := (32160, 13920, 0)) (lZ := 23) (rate := 219) (bmax := 141) (jmax := 36) (tmax := 12)
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    (by decide) (by decide) (by decide) r2m0Tree r2m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot22

theorem shrunk_m0_R3_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 73) (hj_le : (shape F).j ≤ 13)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot1 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K1 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_24K1 h230_box h230_sh (c_out := (32160, 13920, 0)) (lZ := 2) (rate := 1273) (bmax := 73) (jmax := 13) (tmax := 4)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    (by decide) (by decide) (by decide) r3m0Tree r3m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot1

end
end Koala6978.Jet4.Subcase2bAncillaryCore2

end
