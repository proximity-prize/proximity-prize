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
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 699449443392357312 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1470000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 699449443392357312 1 T.l1 &&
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
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 1 then
    decide (T.l1 = 23) &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) 23 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 699449443392357312 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 3 then
    checkFactorFailBox4Weff 32160 13920 4320 T.b0 T.j0 T.t0 symCount24000 699449443392357312 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (32160, 13920, 0) T.l1 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 6 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (bvpGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 4024 false false ≤ 1522000000000 * (T.b0 + 7 * T.j0))
  else if T.m == 7 then
    checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 &&
    decide (enxGood2bCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (32160, 13920, 0) 2 ≤ 1522000000000 * (T.b0 + 7 * T.j0))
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
private theorem g230pGood2bTiles_ok_c0 : ((g230pGood2bTiles.drop 0).take 6).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c6 : ((g230pGood2bTiles.drop 6).take 6).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c12 : ((g230pGood2bTiles.drop 12).take 6).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c18 : ((g230pGood2bTiles.drop 18).take 6).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c24 : ((g230pGood2bTiles.drop 24).take 6).all checkG230pGood2bTile = true := by decide +kernel
private theorem g230pGood2bTiles_ok_c30 : ((g230pGood2bTiles.drop 30).take 6).all checkG230pGood2bTile = true := by decide +kernel
theorem g230pGood2bTiles_ok : g230pGood2bTiles.all checkG230pGood2bTile = true := by
  have h0 : (g230pGood2bTiles.drop 0).all checkG230pGood2bTile = true := by
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 0), List.all_append, g230pGood2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 6 + 0 = 6 by rfl]
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 6), List.all_append, g230pGood2bTiles_ok_c6, Bool.true_and, List.drop_drop, show 6 + 6 = 12 by rfl]
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 12), List.all_append, g230pGood2bTiles_ok_c12, Bool.true_and, List.drop_drop, show 6 + 12 = 18 by rfl]
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 18), List.all_append, g230pGood2bTiles_ok_c18, Bool.true_and, List.drop_drop, show 6 + 18 = 24 by rfl]
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 24), List.all_append, g230pGood2bTiles_ok_c24, Bool.true_and, List.drop_drop, show 6 + 24 = 30 by rfl]
    rw [← List.take_append_drop 6 (g230pGood2bTiles.drop 30), List.all_append, g230pGood2bTiles_ok_c30, Bool.true_and, List.drop_drop, show 6 + 30 = 36 by rfl]
    decide +kernel
  simpa using h0



def p30npGood2bTiles : List Good2bTile := [
  ⟨36, 43, 3, 4, 1, 1, 2, 44⟩,
  ⟨33, 39, 5, 5, 1, 1, 2, 51⟩,
  ⟨30, 32, 6, 6, 1, 1, 2, 46⟩,
  ⟨27, 28, 7, 7, 1, 1, 2, 45⟩,
  ⟨29, 29, 7, 7, 1, 1, 2, 58⟩,
  ⟨30, 32, 7, 7, 1, 1, 2, 64⟩,
  ⟨33, 37, 6, 7, 1, 1, 2, 67⟩,
  ⟨30, 32, 6, 6, 2, 2, 7, 4⟩,
  ⟨27, 32, 7, 7, 2, 2, 7, 4⟩,
  ⟨33, 37, 6, 7, 2, 2, 7, 6⟩,
  ⟨24, 32, 8, 8, 1, 1, 7, 4⟩,
  ⟨24, 26, 8, 8, 2, 2, 7, 4⟩,
  ⟨27, 27, 8, 8, 2, 2, 2, 65⟩,
  ⟨28, 28, 8, 8, 2, 2, 2, 70⟩,
  ⟨29, 32, 8, 8, 2, 2, 2, 75⟩,
  ⟨5, 11, 11, 11, 1, 2, 7, 5⟩,
  ⟨12, 17, 10, 11, 1, 1, 7, 4⟩,
  ⟨12, 17, 10, 10, 2, 2, 7, 4⟩,
  ⟨12, 17, 11, 11, 2, 2, 6, 7⟩,
  ⟨5, 13, 12, 12, 1, 2, 2, 72⟩,
  ⟨18, 23, 9, 10, 1, 1, 7, 4⟩,
  ⟨19, 21, 9, 9, 2, 2, 7, 4⟩,
  ⟨22, 23, 9, 9, 2, 2, 6, 6⟩,
  ⟨18, 23, 10, 10, 2, 2, 6, 7⟩,
  ⟨24, 29, 9, 10, 1, 2, 7, 7⟩,
  ⟨18, 20, 11, 11, 1, 2, 2, 88⟩,
  ⟨4, 10, 11, 11, 3, 3, 7, 4⟩,
  ⟨12, 16, 10, 10, 3, 3, 7, 4⟩,
  ⟨11, 16, 11, 11, 3, 3, 6, 7⟩,
  ⟨19, 21, 9, 9, 3, 3, 7, 4⟩,
  ⟨22, 23, 9, 9, 3, 3, 6, 6⟩,
  ⟨17, 23, 10, 10, 3, 3, 7, 6⟩,
  ⟨24, 29, 9, 10, 3, 3, 7, 7⟩,
  ⟨17, 20, 11, 11, 3, 3, 2, 85⟩,
  ⟨4, 13, 12, 13, 3, 4, 7, 7⟩
]
private theorem p30npGood2bTiles_ok_c0 : ((p30npGood2bTiles.drop 0).take 6).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c6 : ((p30npGood2bTiles.drop 6).take 6).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c12 : ((p30npGood2bTiles.drop 12).take 6).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c18 : ((p30npGood2bTiles.drop 18).take 6).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c24 : ((p30npGood2bTiles.drop 24).take 6).all checkP30npGood2bTile = true := by decide +kernel
private theorem p30npGood2bTiles_ok_c30 : ((p30npGood2bTiles.drop 30).take 6).all checkP30npGood2bTile = true := by decide +kernel
theorem p30npGood2bTiles_ok : p30npGood2bTiles.all checkP30npGood2bTile = true := by
  have h0 : (p30npGood2bTiles.drop 0).all checkP30npGood2bTile = true := by
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 0), List.all_append, p30npGood2bTiles_ok_c0, Bool.true_and, List.drop_drop, show 6 + 0 = 6 by rfl]
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 6), List.all_append, p30npGood2bTiles_ok_c6, Bool.true_and, List.drop_drop, show 6 + 6 = 12 by rfl]
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 12), List.all_append, p30npGood2bTiles_ok_c12, Bool.true_and, List.drop_drop, show 6 + 12 = 18 by rfl]
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 18), List.all_append, p30npGood2bTiles_ok_c18, Bool.true_and, List.drop_drop, show 6 + 18 = 24 by rfl]
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 24), List.all_append, p30npGood2bTiles_ok_c24, Bool.true_and, List.drop_drop, show 6 + 24 = 30 by rfl]
    rw [← List.take_append_drop 6 (p30npGood2bTiles.drop 30), List.all_append, p30npGood2bTiles_ok_c30, Bool.true_and, List.drop_drop, show 6 + 30 = 36 by rfl]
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
