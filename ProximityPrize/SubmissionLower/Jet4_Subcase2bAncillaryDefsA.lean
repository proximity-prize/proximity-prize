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
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 500000000000 * w0)

private def persPr0Tiles_part0 : List Pr0Tile := [
  ⟨1, 18, 3, 4, 1, 1⟩,
  ⟨19, 36, 3, 4, 1, 1⟩,
  ⟨2, 17, 5, 6, 1, 2⟩,
  ⟨18, 32, 5, 5, 1, 1⟩,
  ⟨18, 30, 6, 6, 1, 2⟩,
  ⟨3, 14, 7, 8, 1, 2⟩,
  ⟨15, 27, 7, 7, 1, 2⟩,
  ⟨15, 23, 8, 8, 1, 2⟩]
private theorem persPr0Tiles_part0_ok : persPr0Tiles_part0.all checkPr0Tile = true := by decide +kernel

private def persPr0Tiles_part1 : List Pr0Tile := [
  ⟨3, 10, 9, 9, 1, 3⟩,
  ⟨11, 18, 9, 9, 1, 3⟩,
  ⟨4, 10, 10, 10, 1, 3⟩]
private theorem persPr0Tiles_part1_ok : persPr0Tiles_part1.all checkPr0Tile = true := by decide +kernel

def persPr0Tiles : List Pr0Tile :=
  persPr0Tiles_part0 ++
  persPr0Tiles_part1

theorem persPr0Tiles_all_ok : persPr0Tiles.all checkPr0Tile = true := by
  simp only [persPr0Tiles, List.all_append, Bool.and_eq_true, persPr0Tiles_part0_ok, persPr0Tiles_part1_ok, and_self]


theorem persPr0Tiles_cover :
    (List.range 8).all (fun kj =>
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
    decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r1l (10667, 4667, 0) 26 (10667, 4667, 0) 26 ≤ 180000000000 * w0)
  let ok2 :=
    decide (1 ≤ T.r2l ∧ T.r2l ≤ 500) &&
    (if T.r2m == 0 then
       (decide (T.r2l = 1) || checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l) &&
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r2l (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 765000000000 * w0)
     else if T.r2m == 1 then
       (decide (T.r2l ≤ 56) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l) &&
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r2l (32160, 13920, 0) 8 (32160, 13920, 0) 8 ≤ 765000000000 * w0)
     else if T.r2m == 2 then
       decide (2 ≤ T.r2l) &&
       checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.r2l &&
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r2l (32160, 13920, 0) 8 (32160, 13920, 0) 8 true ≤ 765000000000 * w0)
     else
       (decide (T.r2l ≤ 56) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r2l) &&
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r2l (32160, 13920, 0) 8 (32160, 13920, 0) 8 true ≤ 765000000000 * w0))
  let ok3 :=
    decide (1 ≤ T.r3l ∧ T.r3l ≤ 500) &&
    (decide (T.r3l ≤ 61) || checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.r3l) &&
    (if T.r3m == 1 then
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1600000000000 * w0)
     else
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 true ≤ 1600000000000 * w0))
  ok1 && ok2 && ok3

private def persNotPr0Tiles_part0 : List PersNotPr0Tile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 1, 1, 56, 1, 61⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 1, 1, 56, 1, 61⟩,
  ⟨2, 17, 5, 6, 1, 2, 0, 1, 1, 56, 1, 61⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 1, 1, 56, 1, 61⟩,
  ⟨18, 30, 6, 6, 1, 2, 0, 1, 1, 56, 1, 61⟩,
  ⟨3, 15, 7, 8, 1, 2, 0, 1, 1, 56, 1, 61⟩,
  ⟨16, 27, 7, 7, 1, 2, 0, 1, 1, 56, 1, 61⟩,
  ⟨16, 23, 8, 8, 1, 2, 0, 1, 1, 56, 1, 61⟩]
private theorem persNotPr0Tiles_part0_ok : persNotPr0Tiles_part0.all checkPersNotPr0Tile = true := by decide +kernel

private def persNotPr0Tiles_part1 : List PersNotPr0Tile := [
  ⟨3, 10, 9, 9, 1, 3, 0, 1, 1, 56, 1, 61⟩,
  ⟨11, 18, 9, 9, 1, 3, 0, 1, 1, 56, 1, 61⟩,
  ⟨4, 11, 10, 10, 1, 3, 0, 1, 1, 56, 1, 61⟩]
private theorem persNotPr0Tiles_part1_ok : persNotPr0Tiles_part1.all checkPersNotPr0Tile = true := by decide +kernel

def persNotPr0Tiles : List PersNotPr0Tile :=
  persNotPr0Tiles_part0 ++
  persNotPr0Tiles_part1

theorem persNotPr0Tiles_all_ok : persNotPr0Tiles.all checkPersNotPr0Tile = true := by
  simp only [persNotPr0Tiles, List.all_append, Bool.and_eq_true, persNotPr0Tiles_part0_ok, persNotPr0Tiles_part1_ok, and_self]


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
