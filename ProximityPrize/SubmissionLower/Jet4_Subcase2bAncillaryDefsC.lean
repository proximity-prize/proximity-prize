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
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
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
    decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.r1l (10667, 4667, 0) 26 (10667, 4667, 0) 26 ≤ 225000000000 * w0)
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
    (decide (T.r3l ≤ 26) || checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.r3l) &&
    (if T.r3m == 1 then
       decide (g230BvpOutCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)
     else
       decide (g230EnxSoundCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.r3l (32160, 13920, 0) 2 (32160, 13920, 0) 2 true ≤ 1273000000000 * w0))
  ok1 && ok2 && ok3

private def g230NpTiles_part0 : List G230NpTile := [
  ⟨36, 70, 3, 4, 1, 1, 0, 1, 1, 56, 1, 26⟩,
  ⟨31, 50, 5, 6, 1, 2, 0, 1, 1, 56, 1, 26⟩,
  ⟨51, 70, 5, 6, 1, 2, 1, 12, 0, 12, 1, 39⟩,
  ⟨71, 110, 3, 6, 1, 2, 1, 18, 0, 18, 1, 55⟩,
  ⟨24, 40, 7, 8, 1, 2, 0, 1, 1, 56, 1, 26⟩,
  ⟨19, 29, 9, 9, 1, 3, 0, 1, 1, 56, 1, 26⟩,
  ⟨30, 40, 9, 9, 1, 3, 0, 1, 1, 56, 1, 26⟩,
  ⟨41, 61, 7, 7, 1, 2, 0, 1, 0, 10, 1, 31⟩]
private theorem g230NpTiles_part0_ok : g230NpTiles_part0.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part1 : List G230NpTile := [
  ⟨41, 61, 8, 8, 1, 2, 1, 11, 0, 11, 1, 34⟩,
  ⟨41, 61, 9, 9, 1, 3, 1, 12, 0, 12, 1, 38⟩,
  ⟨62, 104, 7, 9, 1, 3, 1, 18, 0, 18, 1, 54⟩,
  ⟨4, 15, 10, 11, 1, 3, 0, 1, 1, 56, 1, 26⟩,
  ⟨16, 27, 10, 11, 1, 3, 0, 1, 1, 56, 1, 26⟩,
  ⟨28, 39, 10, 10, 1, 3, 0, 1, 1, 56, 1, 26⟩,
  ⟨28, 33, 11, 11, 1, 2, 0, 1, 0, 10, 1, 30⟩,
  ⟨34, 39, 11, 11, 1, 2, 1, 12, 0, 12, 1, 37⟩]
private theorem g230NpTiles_part1_ok : g230NpTiles_part1.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part2 : List G230NpTile := [
  ⟨28, 33, 11, 11, 3, 3, 0, 1, 0, 10, 1, 30⟩,
  ⟨34, 39, 11, 11, 3, 3, 1, 12, 0, 12, 1, 37⟩,
  ⟨40, 50, 10, 11, 1, 3, 1, 13, 0, 13, 1, 40⟩,
  ⟨4, 15, 12, 13, 1, 4, 0, 1, 1, 56, 1, 26⟩,
  ⟨16, 27, 12, 12, 1, 4, 0, 1, 1, 56, 1, 26⟩,
  ⟨16, 21, 13, 13, 1, 2, 0, 1, 0, 10, 1, 30⟩,
  ⟨22, 27, 13, 13, 1, 2, 1, 12, 0, 12, 1, 35⟩,
  ⟨16, 21, 13, 13, 3, 4, 0, 1, 0, 10, 1, 30⟩]
private theorem g230NpTiles_part2_ok : g230NpTiles_part2.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part3 : List G230NpTile := [
  ⟨22, 27, 13, 13, 3, 4, 1, 12, 0, 12, 1, 35⟩,
  ⟨28, 39, 12, 12, 1, 4, 1, 12, 0, 12, 1, 35⟩,
  ⟨28, 39, 13, 13, 1, 4, 1, 13, 0, 13, 1, 39⟩,
  ⟨40, 50, 12, 13, 1, 4, 1, 15, 0, 15, 1, 45⟩,
  ⟨51, 74, 10, 11, 1, 3, 1, 17, 0, 17, 1, 50⟩,
  ⟨75, 97, 10, 11, 1, 3, 1, 22, 0, 22, 1, 66⟩,
  ⟨51, 72, 12, 13, 1, 4, 1, 18, 0, 18, 1, 54⟩,
  ⟨73, 93, 12, 13, 1, 4, 1, 23, 0, 23, 1, 67⟩]
private theorem g230NpTiles_part3_ok : g230NpTiles_part3.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part4 : List G230NpTile := [
  ⟨6, 16, 14, 14, 1, 3, 0, 1, 0, 10, 1, 29⟩,
  ⟨17, 26, 14, 14, 1, 3, 1, 12, 0, 12, 1, 36⟩,
  ⟨6, 16, 15, 15, 1, 3, 1, 12, 0, 12, 1, 34⟩,
  ⟨17, 26, 15, 15, 1, 3, 1, 14, 0, 14, 1, 40⟩,
  ⟨5, 15, 14, 15, 4, 5, 0, 1, 0, 10, 1, 28⟩,
  ⟨16, 26, 14, 14, 4, 4, 1, 12, 0, 12, 1, 35⟩,
  ⟨16, 26, 15, 15, 4, 5, 1, 14, 0, 14, 1, 40⟩,
  ⟨6, 26, 16, 16, 1, 5, 1, 13, 0, 13, 1, 39⟩]
private theorem g230NpTiles_part4_ok : g230NpTiles_part4.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part5 : List G230NpTile := [
  ⟨27, 37, 14, 14, 1, 3, 1, 14, 0, 14, 1, 42⟩,
  ⟨38, 47, 14, 14, 1, 3, 1, 17, 0, 17, 1, 50⟩,
  ⟨27, 47, 15, 15, 1, 3, 1, 16, 0, 16, 1, 46⟩,
  ⟨27, 37, 14, 14, 4, 4, 1, 14, 0, 14, 1, 42⟩,
  ⟨38, 47, 14, 14, 4, 4, 1, 17, 0, 17, 1, 50⟩,
  ⟨27, 47, 15, 15, 4, 5, 1, 16, 0, 16, 1, 46⟩,
  ⟨27, 47, 16, 16, 1, 5, 1, 17, 0, 17, 1, 49⟩,
  ⟨48, 68, 14, 15, 1, 5, 1, 19, 0, 19, 1, 56⟩]
private theorem g230NpTiles_part5_ok : g230NpTiles_part5.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part6 : List G230NpTile := [
  ⟨69, 89, 14, 15, 1, 5, 1, 23, 0, 23, 1, 67⟩,
  ⟨48, 84, 16, 16, 1, 5, 1, 21, 0, 21, 1, 60⟩,
  ⟨6, 25, 17, 18, 1, 6, 1, 15, 0, 15, 1, 43⟩,
  ⟨26, 44, 17, 18, 1, 6, 1, 18, 0, 18, 1, 52⟩,
  ⟨7, 25, 19, 20, 1, 6, 1, 18, 0, 18, 1, 50⟩,
  ⟨26, 44, 19, 20, 1, 6, 1, 20, 0, 20, 1, 57⟩,
  ⟨45, 63, 17, 18, 1, 6, 1, 21, 0, 21, 1, 60⟩,
  ⟨64, 82, 17, 18, 1, 6, 1, 24, 0, 24, 1, 68⟩]
private theorem g230NpTiles_part6_ok : g230NpTiles_part6.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part7 : List G230NpTile := [
  ⟨45, 61, 19, 20, 1, 6, 1, 22, 0, 22, 1, 64⟩,
  ⟨62, 77, 19, 20, 1, 6, 1, 24, 0, 24, 1, 70⟩,
  ⟨7, 38, 21, 22, 1, 7, 1, 20, 0, 20, 1, 56⟩,
  ⟨8, 38, 23, 23, 1, 7, 1, 21, 0, 21, 1, 61⟩,
  ⟨39, 54, 21, 22, 1, 4, 1, 23, 0, 23, 1, 65⟩,
  ⟨55, 70, 21, 22, 1, 4, 1, 24, 0, 24, 1, 70⟩,
  ⟨39, 54, 21, 22, 5, 7, 1, 23, 0, 23, 1, 65⟩,
  ⟨55, 70, 21, 22, 5, 7, 1, 24, 0, 24, 1, 70⟩]
private theorem g230NpTiles_part7_ok : g230NpTiles_part7.all checkNpTile = true := by decide +kernel

private def g230NpTiles_part8 : List G230NpTile := [
  ⟨39, 62, 23, 23, 1, 7, 1, 24, 0, 24, 1, 69⟩,
  ⟨8, 33, 24, 25, 1, 8, 1, 22, 0, 22, 1, 63⟩,
  ⟨34, 58, 24, 25, 1, 8, 1, 24, 0, 24, 1, 69⟩,
  ⟨11, 46, 26, 27, 1, 5, 1, 24, 0, 24, 1, 67⟩,
  ⟨9, 27, 26, 27, 6, 9, 1, 24, 0, 24, 1, 67⟩,
  ⟨28, 46, 26, 27, 6, 9, 1, 25, 0, 25, 1, 71⟩,
  ⟨10, 32, 28, 30, 1, 10, 1, 25, 0, 25, 1, 70⟩]
private theorem g230NpTiles_part8_ok : g230NpTiles_part8.all checkNpTile = true := by decide +kernel

def g230NpTiles : List G230NpTile :=
  g230NpTiles_part0 ++
  g230NpTiles_part1 ++
  g230NpTiles_part2 ++
  g230NpTiles_part3 ++
  g230NpTiles_part4 ++
  g230NpTiles_part5 ++
  g230NpTiles_part6 ++
  g230NpTiles_part7 ++
  g230NpTiles_part8

theorem g230NpTiles_all_ok : g230NpTiles.all checkNpTile = true := by
  simp only [g230NpTiles, List.all_append, Bool.and_eq_true, g230NpTiles_part0_ok, g230NpTiles_part1_ok, g230NpTiles_part2_ok, g230NpTiles_part3_ok, g230NpTiles_part4_ok, g230NpTiles_part5_ok, g230NpTiles_part6_ok, g230NpTiles_part7_ok, g230NpTiles_part8_ok, and_self]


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
