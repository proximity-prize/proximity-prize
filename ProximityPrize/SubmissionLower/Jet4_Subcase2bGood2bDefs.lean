import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsD
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBoxUb
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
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
  let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133444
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
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133444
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
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133444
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
  pureSingCost b1 j1 t1 c0 (10667, 4667, 0) 26 1 + pureSingCost b1 j1 t1 c0 (4024, 1679, 0) 1 1

def checkPr0Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 36 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 201 (32160, 13920, 0) 2 32160 false true ≤
    675000000000 * (T.b0 + 7 * T.j0))

def checkK200Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 36 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 20 (32160, 13920, 0) 2 32160 false true ≤
    4600000000000 * (T.b0 + 7 * T.j0))

def checkM0Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 26 (32160, 13920, 0) 2 308 true false + m0SepExtra T.b1 T.j1 T.t1 ≤
    1300000000000 * (T.b0 + 7 * T.j0)) &&
  decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 20 (32160, 13920, 0) 2 308 true false + m0SepExtra T.b1 T.j1 T.t1 ≤
    4500000000000 * (T.b0 + 7 * T.j0))

def checkG230pGood2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 20) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 20 (32160, 13920, 0) 2 4024 false false ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 20) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 20 (32160, 13920, 0) 2 ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 4500000000000 * (T.b0 + 7 * T.j0))
  else false

def checkP30npGood2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 45 ∧ T.j1 ≤ 14 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 8) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 8 (32160, 13920, 0) 2 4024 false false ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 8) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 8 (32160, 13920, 0) 2 ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 layerNeed24000_6976 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 4800000000000 * (T.b0 + 7 * T.j0))
  else false

def checkG230Not30Good2bTile (T : Good2bTile) : Bool :=
  decide (T.b1 ≤ 120 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 ∧ 1 ≤ T.l1 ∧ T.l1 ≤ 400) &&
  if T.m == 0 then
    decide (T.l1 = 26) &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 26 (32160, 13920, 0) 2 4024 false false ≤ 1300000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 26) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) 26 (32160, 13920, 0) 2 ≤ 1300000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1300000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (10667, 4667, 0) T.l1 (32160, 13920, 0) 2 ≤ 1300000000000 * (T.b0 + 7 * T.j0))
  else false

private def pr0Good2bTiles_part0 : List Good2bTile := [
  ⟨1, 18, 3, 4, 1, 1, 0, 201⟩,
  ⟨19, 27, 3, 3, 1, 1, 0, 201⟩,
  ⟨28, 36, 3, 3, 1, 1, 0, 201⟩,
  ⟨19, 26, 4, 4, 1, 1, 0, 201⟩,
  ⟨27, 34, 4, 4, 1, 1, 0, 201⟩,
  ⟨2, 17, 5, 6, 1, 2, 0, 201⟩,
  ⟨18, 25, 5, 5, 1, 1, 0, 201⟩,
  ⟨26, 32, 5, 5, 1, 1, 0, 201⟩]
private theorem pr0Good2bTiles_part0_ok : pr0Good2bTiles_part0.all checkPr0Good2bTile = true := by decide +kernel

private def pr0Good2bTiles_part1 : List Good2bTile := [
  ⟨18, 23, 6, 6, 1, 2, 0, 201⟩,
  ⟨24, 29, 6, 6, 1, 2, 0, 201⟩,
  ⟨30, 30, 6, 6, 1, 2, 0, 201⟩,
  ⟨3, 14, 7, 8, 1, 2, 0, 201⟩,
  ⟨15, 20, 7, 7, 1, 2, 0, 201⟩,
  ⟨21, 27, 7, 7, 1, 2, 0, 201⟩,
  ⟨15, 23, 8, 8, 1, 2, 0, 201⟩,
  ⟨3, 18, 9, 9, 1, 3, 0, 201⟩,
  ⟨4, 10, 10, 10, 1, 3, 0, 201⟩]
private theorem pr0Good2bTiles_part1_ok : pr0Good2bTiles_part1.all checkPr0Good2bTile = true := by decide +kernel

def pr0Good2bTiles : List Good2bTile :=
  pr0Good2bTiles_part0 ++
  pr0Good2bTiles_part1

theorem pr0Good2bTiles_ok : pr0Good2bTiles.all checkPr0Good2bTile = true := by
  simp only [pr0Good2bTiles, List.all_append, Bool.and_eq_true, pr0Good2bTiles_part0_ok, pr0Good2bTiles_part1_ok, and_self]


private def k200Good2bTiles_part0 : List Good2bTile := [
  ⟨1, 18, 3, 4, 1, 1, 0, 20⟩,
  ⟨19, 36, 3, 4, 1, 1, 0, 20⟩,
  ⟨2, 17, 5, 5, 1, 1, 0, 20⟩,
  ⟨2, 17, 6, 6, 1, 2, 0, 20⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 20⟩,
  ⟨18, 23, 6, 6, 1, 2, 0, 20⟩,
  ⟨24, 30, 6, 6, 1, 2, 0, 20⟩,
  ⟨3, 14, 7, 7, 1, 2, 0, 20⟩]
private theorem k200Good2bTiles_part0_ok : k200Good2bTiles_part0.all checkK200Good2bTile = true := by decide +kernel

private def k200Good2bTiles_part1 : List Good2bTile := [
  ⟨3, 14, 8, 8, 1, 2, 0, 20⟩,
  ⟨15, 20, 7, 7, 1, 2, 0, 20⟩,
  ⟨21, 27, 7, 7, 1, 1, 0, 20⟩,
  ⟨21, 23, 7, 7, 2, 2, 0, 20⟩,
  ⟨24, 26, 7, 7, 2, 2, 0, 20⟩,
  ⟨27, 27, 7, 7, 2, 2, 0, 20⟩,
  ⟨15, 19, 8, 8, 1, 2, 0, 20⟩,
  ⟨20, 23, 8, 8, 1, 1, 0, 20⟩,
  ⟨20, 21, 8, 8, 2, 2, 0, 20⟩]
private theorem k200Good2bTiles_part1_ok : k200Good2bTiles_part1.all checkK200Good2bTile = true := by decide +kernel

private def k200Good2bTiles_part2 : List Good2bTile := [
  ⟨22, 22, 8, 8, 2, 2, 0, 20⟩,
  ⟨23, 23, 8, 8, 2, 2, 0, 20⟩,
  ⟨3, 10, 9, 9, 1, 3, 0, 20⟩,
  ⟨11, 14, 9, 9, 1, 2, 0, 20⟩,
  ⟨15, 17, 9, 9, 1, 2, 0, 20⟩,
  ⟨18, 18, 9, 9, 1, 2, 0, 20⟩,
  ⟨11, 14, 9, 9, 3, 3, 0, 20⟩,
  ⟨15, 17, 9, 9, 3, 3, 0, 20⟩,
  ⟨18, 18, 9, 9, 3, 3, 0, 20⟩,
  ⟨4, 10, 10, 10, 1, 3, 0, 20⟩]
private theorem k200Good2bTiles_part2_ok : k200Good2bTiles_part2.all checkK200Good2bTile = true := by decide +kernel

def k200Good2bTiles : List Good2bTile :=
  k200Good2bTiles_part0 ++
  k200Good2bTiles_part1 ++
  k200Good2bTiles_part2

theorem k200Good2bTiles_ok : k200Good2bTiles.all checkK200Good2bTile = true := by
  simp only [k200Good2bTiles, List.all_append, Bool.and_eq_true, k200Good2bTiles_part0_ok, k200Good2bTiles_part1_ok, k200Good2bTiles_part2_ok, and_self]


def m0Good2bTiles : List Good2bTile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 31⟩,
  ⟨2, 10, 5, 6, 1, 2, 0, 31⟩,
  ⟨11, 19, 5, 6, 1, 2, 0, 31⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 31⟩,
  ⟨20, 25, 5, 6, 1, 2, 0, 31⟩,
  ⟨27, 32, 5, 6, 1, 1, 0, 31⟩,
  ⟨27, 30, 6, 6, 2, 2, 0, 31⟩,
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
  ⟨21, 27, 7, 8, 1, 1, 0, 31⟩,
  ⟨21, 26, 7, 7, 2, 2, 0, 31⟩,
  ⟨21, 22, 8, 8, 2, 2, 0, 31⟩,
  ⟨23, 23, 8, 8, 2, 2, 0, 31⟩,
  ⟨15, 18, 9, 9, 1, 1, 0, 31⟩,
  ⟨15, 16, 9, 9, 2, 2, 0, 31⟩,
  ⟨17, 18, 9, 9, 2, 2, 0, 31⟩,
  ⟨18, 18, 9, 9, 2, 2, 0, 31⟩,
  ⟨15, 16, 9, 9, 3, 3, 0, 31⟩,
  ⟨17, 18, 9, 9, 3, 3, 0, 31⟩,
  ⟨18, 18, 9, 9, 3, 3, 0, 31⟩,
  ⟨30, 30, 6, 6, 2, 2, 0, 26⟩,
  ⟨27, 27, 7, 7, 1, 2, 0, 26⟩
,
  ⟨26, 26, 5, 6, 1, 2, 0, 31⟩,
  ⟨27, 27, 7, 7, 2, 2, 0, 31⟩]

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

-- Recomputed for A = 179613. Each interval fixes j and t.
private def g230pGood2bTiles_part0 : List Good2bTile := [
  ⟨1, 19, 3, 4, 1, 1, 0, 20⟩,
  ⟨20, 38, 3, 4, 1, 1, 0, 20⟩,
  ⟨2, 17, 5, 5, 1, 1, 0, 20⟩,
  ⟨2, 17, 6, 6, 1, 2, 0, 20⟩,
  ⟨18, 32, 5, 5, 1, 1, 0, 20⟩,
  ⟨18, 24, 6, 6, 1, 2, 0, 20⟩,
  ⟨25, 30, 6, 6, 1, 2, 0, 20⟩,
  ⟨3, 15, 7, 7, 1, 2, 0, 20⟩]
private theorem g230pGood2bTiles_part0_ok : g230pGood2bTiles_part0.all checkG230pGood2bTile = true := by decide +kernel

private def g230pGood2bTiles_part1 : List Good2bTile := [
  ⟨3, 15, 8, 8, 1, 2, 0, 20⟩,
  ⟨16, 21, 7, 7, 1, 2, 0, 20⟩,
  ⟨22, 27, 7, 7, 1, 1, 0, 20⟩,
  ⟨22, 24, 7, 7, 2, 2, 0, 20⟩,
  ⟨25, 27, 7, 7, 2, 2, 0, 20⟩,
  ⟨16, 19, 8, 8, 1, 2, 0, 20⟩,
  ⟨20, 23, 8, 8, 1, 1, 0, 20⟩,
  ⟨20, 21, 8, 8, 2, 2, 0, 20⟩]
private theorem g230pGood2bTiles_part1_ok : g230pGood2bTiles_part1.all checkG230pGood2bTile = true := by decide +kernel

private def g230pGood2bTiles_part2 : List Good2bTile := [
  ⟨22, 22, 8, 8, 2, 2, 0, 20⟩,
  ⟨23, 23, 8, 8, 2, 2, 0, 20⟩,
  ⟨3, 10, 9, 9, 1, 3, 0, 20⟩,
  ⟨11, 14, 9, 9, 1, 2, 0, 20⟩,
  ⟨15, 18, 9, 9, 1, 1, 0, 20⟩,
  ⟨15, 16, 9, 9, 2, 2, 0, 20⟩,
  ⟨17, 18, 9, 9, 2, 2, 0, 20⟩,
  ⟨11, 14, 9, 9, 3, 3, 0, 20⟩]
private theorem g230pGood2bTiles_part2_ok : g230pGood2bTiles_part2.all checkG230pGood2bTile = true := by decide +kernel

private def g230pGood2bTiles_part3 : List Good2bTile := [
  ⟨15, 16, 9, 9, 3, 3, 0, 20⟩,
  ⟨17, 18, 9, 9, 3, 3, 0, 20⟩,
  ⟨4, 11, 10, 10, 1, 3, 0, 20⟩]
private theorem g230pGood2bTiles_part3_ok : g230pGood2bTiles_part3.all checkG230pGood2bTile = true := by decide +kernel

def g230pGood2bTiles : List Good2bTile :=
  g230pGood2bTiles_part0 ++
  g230pGood2bTiles_part1 ++
  g230pGood2bTiles_part2 ++
  g230pGood2bTiles_part3

theorem g230pGood2bTiles_ok : g230pGood2bTiles.all checkG230pGood2bTile = true := by
  simp only [g230pGood2bTiles, List.all_append, Bool.and_eq_true, g230pGood2bTiles_part0_ok, g230pGood2bTiles_part1_ok, g230pGood2bTiles_part2_ok, g230pGood2bTiles_part3_ok, and_self]


private def p30npGood2bTiles_part0 : List Good2bTile := [
  ⟨36, 45, 3, 4, 1, 1, 2, 19⟩,
  ⟨33, 41, 5, 5, 1, 1, 2, 26⟩,
  ⟨31, 39, 6, 6, 1, 2, 2, 29⟩,
  ⟨28, 37, 7, 7, 1, 2, 2, 27⟩,
  ⟨24, 29, 8, 8, 1, 2, 2, 23⟩,
  ⟨30, 35, 8, 8, 1, 2, 7, 5⟩,
  ⟨19, 22, 9, 9, 1, 2, 7, 1⟩,
  ⟨23, 25, 9, 9, 1, 2, 7, 3⟩]
private theorem p30npGood2bTiles_part0_ok : p30npGood2bTiles_part0.all checkP30npGood2bTile = true := by decide +kernel

private def p30npGood2bTiles_part1 : List Good2bTile := [
  ⟨19, 22, 9, 9, 3, 3, 7, 1⟩,
  ⟨23, 25, 9, 9, 3, 3, 7, 3⟩,
  ⟨26, 32, 9, 9, 1, 3, 7, 5⟩,
  ⟨12, 16, 10, 10, 1, 2, 7, 1⟩,
  ⟨17, 20, 10, 10, 1, 2, 7, 3⟩,
  ⟨12, 16, 10, 10, 3, 3, 7, 1⟩,
  ⟨17, 20, 10, 10, 3, 3, 7, 3⟩,
  ⟨21, 28, 10, 10, 1, 3, 7, 5⟩]
private theorem p30npGood2bTiles_part1_ok : p30npGood2bTiles_part1.all checkP30npGood2bTile = true := by decide +kernel

private def p30npGood2bTiles_part2 : List Good2bTile := [
  ⟨5, 14, 11, 11, 1, 2, 7, 2⟩,
  ⟨4, 9, 11, 11, 3, 3, 7, 1⟩,
  ⟨10, 14, 11, 11, 3, 3, 7, 3⟩,
  ⟨15, 24, 11, 11, 1, 3, 7, 5⟩,
  ⟨4, 18, 12, 13, 1, 4, 7, 4⟩]
private theorem p30npGood2bTiles_part2_ok : p30npGood2bTiles_part2.all checkP30npGood2bTile = true := by decide +kernel

def p30npGood2bTiles : List Good2bTile :=
  p30npGood2bTiles_part0 ++
  p30npGood2bTiles_part1 ++
  p30npGood2bTiles_part2

theorem p30npGood2bTiles_ok : p30npGood2bTiles.all checkP30npGood2bTile = true := by
  simp only [p30npGood2bTiles, List.all_append, Bool.and_eq_true, p30npGood2bTiles_part0_ok, p30npGood2bTiles_part1_ok, p30npGood2bTiles_part2_ok, and_self]


theorem pr0Good2bTiles_cover :
    (List.range 8).all (fun j0 =>
      let j := j0 + 3
      (List.range (j / 3)).all (fun t0 =>
        let t := t0 + 1
        let blo := max 1 ((j - t + 1) / 2)
        (List.range (pr0Sh0MaxB j + 1 - blo)).all (fun db =>
          pr0Good2bTiles.any (fun T => tileCovers T (blo + db) j t)))) = true := by decide +kernel

theorem k200Good2bTiles_cover :
    (List.range 8).all (fun j0 =>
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
    (List.range 12).all (fun j0 =>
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
