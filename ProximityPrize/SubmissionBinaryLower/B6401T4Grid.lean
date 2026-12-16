import ProximityPrize.SubmissionBinaryLower.B6401IntFarkas
set_option Elab.async false

-- merged module B6401T4Rows
section Merged_B6401T4Rows

set_option Elab.async false

/-!
# Shared Exact Sparse-Row Builders for Table 4A (32 non-`K` branches) and Table 4B (84 `K ≠ 0` branches)

Both the kernel-`decide` certificate modules (`B6401CertsT4a`, `B6401CertsT4b1`, `B6401CertsT4b2`)
and the algebraic soundness module (`B6401Table4Alg`) import this file so that the `Array SparseRow`
checked by `checkT4Bucket` and the `Array SparseRow` proved satisfied by algebraic `ker(D)` bounds
are **definitionally identical**!

All LHS entries are exact integers scaled by `BASE_DEN = 4 * N = 8,388,608`.
All static RHS fractions share denominator `BASE_DEN` so `dualRhsFrac` merges them in `O(1)` with
zero denominator blowup.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401T4Rows

open B6401Params B6401IntFarkas

/-! ### Exact coefficient & RHS constructors -/

/-- Scale an integer coefficient `k` by `BASE_DEN = 4 * N`. -/
@[inline] def cI (k : ℤ) : ℤ := k * BASE_DEN

/-- Scale a half-integer `k / 2` by `BASE_DEN = 4 * N`. -/
@[inline] def cH (k : ℤ) : ℤ := k * (2 * (N : ℤ))

/-- Scale a quarter-integer `k / 4` by `BASE_DEN = 4 * N`. -/
@[inline] def cQ (k : ℤ) : ℤ := k * (N : ℤ)

/-- Scale `k * (wY / N)` by `BASE_DEN = 4 * N`. -/
@[inline] def cW (k : ℤ) : ℤ := k * (4 * (wY : ℤ))

/-- Static inequality row with RHS `num4 / 4 + (if eps then 30 / N else 0)` over `BASE_DEN = 4 * N`. -/
@[inline] def mkStat (entries : List (Nat × Int)) (num4 : ℤ) (eps : Bool := true) : SparseRow :=
  { entries := entries
    rhsNum := num4 * (N : ℤ) + if eps then 120 else 0
    rhsDen := BASE_DEN }

/-- Static equality row with RHS `num4 / 4` over `BASE_DEN = 4 * N`. -/
@[inline] def mkEq (entries : List (Nat × Int)) (num4 : ℤ := 0) : SparseRow :=
  { entries := entries
    rhsNum := num4 * (N : ℤ)
    rhsDen := BASE_DEN }

/-- Common prefix of `ubRows` and `eqRows` shared by ALL 116 Table 4 branches! -/
def baseT4Rows (ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    List SparseRow × List SparseRow :=
  let eq0 : SparseRow := mkEq [(0, cI 1), (1, cI 1), (2, cI 1), (3, cI 1)] 4
  let ubCore : List SparseRow := [
    mkStat [(0, cI (-1)), (5, cI 1)] 0 false,
    mkStat [(1, cI (-1)), (6, cI 1)] 0 false,
    mkStat [(2, cI (-1)), (7, cI 1)] 0 false,
    mkStat [(3, cI (-1)), (8, cI 1)] 0 false,
    { entries := [(5, cI (-1)), (6, cI (-1)), (7, cI (-1)), (8, cI (-1))]
      rhsNum := -4 * (A : ℤ), rhsDen := BASE_DEN },
    { entries := [(ic, cI (-1))], rhsNum := -(cLoNum : ℤ), rhsDen := (cLoDen : ℤ) },
    { entries := [(ic, cI 1)], rhsNum := (cHiNum : ℤ), rhsDen := (cHiDen : ℤ) },
    { entries := [(6, cI 1), (7, cI 3), (8, cI 5), (ic, cW (-1))]
      rhsNum := 4 * (-(wY : ℤ) + 1), rhsDen := BASE_DEN },
    { entries := [(3, cI 1), (4, cI 2), (ic, cW (-1))]
      rhsNum := 4 * (-5 * (wY : ℤ) + 1), rhsDen := BASE_DEN }
  ]
  let ubLoG : List SparseRow :=
    if loGNum > 0 then
      [{ entries := [(5, cI (-1)), (6, cI 1), (7, cI 3), (8, cI 5), (ic, cW (-1))]
         rhsNum := (-(wY : ℤ) + 1) * (loGDen : ℤ) - (loGNum : ℤ) * (N : ℤ)
         rhsDen := (N : ℤ) * (loGDen : ℤ) }]
    else []
  let ubHiG : List SparseRow :=
    if hiGNum < hiGDen then
      [{ entries := [(5, cI 1), (6, cI (-1)), (7, cI (-3)), (8, cI (-5)), (ic, cW 1)]
         rhsNum := ((wY : ℤ) - 1) * (hiGDen : ℤ) + (hiGNum : ℤ) * (N : ℤ)
         rhsDen := (N : ℤ) * (hiGDen : ℤ) }]
    else []
  (ubCore ++ ubLoG ++ ubHiG, [eq0])

/-! ### Part 1: Table 4A (32 non-`K` branches) -/

/-- Branch tag for Table 4A (`36` total branches):
- `det` (1), `p0_zero` (1)
- `P0(m21Nz, rGt, p0M10D4, q2M21M10)` (2 + 8 = 10 valid combos)
- `b1c1(rGt, r4g4, bCase)` (2 × 2 × 6 = 24 combos; `bCase ∈ 0..5`:
  `0=B1_D2_holds, 1=B1_D2_fail, 2=B2_ODE_holds, 3=B2_ODE_fail, 4=B2_W2b_ODE_holds, 5=B2_W2b_ODE_fail`) -/
inductive T4ABranch where
  | det
  | p0Zero
  | p0 (m21Nz rGt p0M10D4 q2M21M10 : Bool)
  | b1c1 (rGt r4g4 : Bool) (bCase : Nat)
  deriving Repr, DecidableEq

def t4aNumVars : T4ABranch → Nat
  | .det => 10
  | .p0Zero => 10
  | .p0 .. => 23
  | .b1c1 .. => 21

/-- Static `(ubExtra, eqExtra)` rows for each of the 32 Table 4A branches, matching
`gen_exact_master_6401.build_nonK_branch_specs` row-for-row! -/
def t4aStaticRows : T4ABranch → List SparseRow × List SparseRow
  | .det =>
    let ic := 9
    ([mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (ic, cH (-9))] (-50),
      mkStat [(2, cI 2), (3, cI 5), (4, cI 3), (ic, cQ (-3))] (-8)], [])
  | .p0Zero =>
    let ic := 9
    ([mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (ic, cH (-9))] (-50),
      mkStat [(6, cI 2), (7, cI 4), (8, cI 6), (ic, cI (-1))] (-12)], [])
  | .p0 m21Nz rGt p0M10D4 q2M21M10 =>
    let ic := 22
    let rCore : List SparseRow := [
      mkStat [(9, cH 1), (13, cI 1), (ic, cH (-1))] (-6),
      mkStat [(9, cH 1), (14, cI 1), (ic, cH (-1))] (-4),
      mkStat [(15, cI 1), (1, cI (-1))] 0 false,
      mkStat [(16, cI 1), (2, cI (-1))] 0 false,
      mkStat [(17, cI 1), (3, cI (-1))] 0 false,
      mkStat [(18, cI 1), (4, cI (-1))] 0 false,
      mkStat [(19, cI 1), (15, cI (-1))] 0 false,
      mkStat [(20, cI 1), (16, cI (-1))] 0 false,
      mkStat [(21, cI 1), (17, cI (-1))] 0 false,
      mkStat [(19, cI 1), (6, cI (-1))] 0 false,
      mkStat [(20, cI 1), (7, cI (-1))] 0 false,
      mkStat [(21, cI 1), (8, cI (-1))] 0 false,
      mkStat [(6, cI 1), (19, cI (-1)), (1, cI (-1)), (15, cI 1)] 0 false,
      mkStat [(7, cI 1), (20, cI (-1)), (2, cI (-1)), (16, cI 1)] 0 false,
      mkStat [(8, cI 1), (21, cI (-1)), (3, cI (-1)), (17, cI 1)] 0 false,
      mkStat [(1, cI 4), (15, cI (-3)), (2, cI 16), (16, cI (-5)), (3, cI 34), (17, cI (-5)), (4, cI 18), (ic, cH (-9))] (-50),
      { entries := [(6, cI 2), (19, cI (-1)), (7, cI 4), (20, cI (-1)), (8, cI 6), (21, cI (-1)), (ic, cW (-1))]
        rhsNum := 4 * (-(wY : ℤ) + 1), rhsDen := BASE_DEN },
      mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (9, cI 1), (ic, cI (-1))] (-12)
    ]
    let rM21 : List SparseRow :=
      if !m21Nz then [mkStat [(2, cI 2), (3, cI 4), (4, cI 2), (ic, cH (-1))] (-4)]
      else
        [mkStat [(9, cH 1), (12, cI 1), (ic, cH (-1))] (-8),
         mkStat [(10, cI 1), (12, cI 2), (ic, cI (-1))] (-14)]
    let rQ2 : List SparseRow :=
      if !q2M21M10 then
        [mkStat [(10, cI 1), (13, cI 2), (ic, cI (-1))] (-10),
         mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (13, cI (-2))] 0]
      else
        [mkStat [(10, cI 1), (14, cI 2), (ic, cI (-1))] (-6),
         mkStat [(1, cI 1), (15, cI (-1)), (2, cI 4), (16, cI (-2)), (3, cI 8), (17, cI (-2)), (4, cI 4), (12, cI (-1)), (14, cI (-1))] 0]
    let (rR, eqR) : List SparseRow × List SparseRow :=
      if !rGt then
        ([mkStat [(9, cI (-1)), (10, cI 1)] 2,
          mkStat [(9, cI (-1)), (11, cI 1)] 2,
          mkStat [(15, cI 1), (16, cI 3), (17, cI 5), (18, cI 2), (9, cI (-4)), (ic, cH (-1))] (-2)], [])
      else
        ([mkStat [(9, cI 1), (10, cI (-1))] (-2),
          mkStat [(15, cI 1), (16, cI 3), (17, cI 5), (18, cI 2), (10, cI (-4)), (ic, cH (-1))] (-10)],
         [mkEq [(10, cI 1), (11, cI (-1))] 0])
    let rP0 : List SparseRow :=
      if !p0M10D4 then [mkStat [(2, cI 1), (16, cI 1), (3, cI 3), (17, cI 1), (4, cI 2), (10, cI (-2)), (12, cI (-1))] 0]
      else
        [mkStat [(10, cI 1), (14, cI 2), (ic, cI (-1))] (-6),
         mkStat [(2, cI 1), (16, cI 1), (3, cI 3), (17, cI 1), (4, cI 2), (9, cI (-2)), (14, cI (-1))] 0]
    (rCore ++ rM21 ++ rQ2 ++ rR ++ rP0, eqR)
  | .b1c1 rGt r4g4 bCase =>
    let ic := 20
    let eq0 : List SparseRow := [mkEq [(2, cI 1), (3, cI 3), (4, cI 2), (14, cI 1), (15, cI 1), (16, cI 1), (11, cI (-1))] 0]
    let rCore : List SparseRow := [
      mkStat [(14, cI 1), (1, cI (-1))] 0 false,
      mkStat [(15, cI 1), (2, cI (-1)), (3, cI (-1))] 0 false,
      mkStat [(19, cI 1), (18, cI (-1))] 0 false,
      mkStat [(18, cI 1), (19, cI 1), (9, cH (-1))] 0,
      mkStat [(1, cI 1), (2, cI 3), (3, cI 3), (14, cI (-1)), (15, cI (-3)), (17, cI (-1))] 0,
      mkStat [(11, cI 8), (17, cI 1), (10, cI (-1)), (ic, cI (-4))] (-40),
      mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (10, cI (-1)), (ic, cI (-4))] (-40),
      mkStat [(3, cI 1), (4, cI 2), (10, cI (-1))] 0,
      mkStat [(10, cI 1), (ic, cH (-1))] (-10),
      mkStat [(9, cH 1), (10, cH (-1)), (11, cI 1), (ic, cQ (-1))] (-1),
      mkStat [(11, cI 2), (12, cI 1), (ic, cI (-1))] (-10),
      mkStat [(11, cI 2), (13, cI 1), (ic, cI (-1))] (-10),
      mkStat [(6, cI 1), (7, cI 1), (14, cI (-1)), (15, cI (-1)), (16, cI (-1)), (13, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (11, cI (-8)), (17, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 8), (3, cI 20), (4, cI 10), (11, cI (-5)), (17, cI (-1))] 0,
      mkStat [(1, cI 1), (2, cI 6), (3, cI 12), (4, cI 6), (11, cI (-3)), (17, cI (-1))] 0,
      mkStat [(18, cI 4), (17, cI (-1))] 0,
      mkStat [(18, cI 2), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 3), (14, cI (-1)), (15, cI (-3)), (16, cI (-1))] 0
    ]
    let (rR, eqR) : List SparseRow × List SparseRow :=
      if !rGt then ([mkStat [(9, cI (-1)), (12, cI 1)] 2, mkStat [(9, cI (-1)), (13, cI 1)] 2], [])
      else ([mkStat [(9, cI 1), (12, cI (-1))] (-2)], [mkEq [(12, cI 1), (13, cI (-1))] 0])
    let rT : List SparseRow :=
      if !r4g4 then [mkStat [(17, cI 1), (9, cI (-4)), (ic, cH (-1))] (-2)]
      else [mkStat [(17, cI 1), (10, cI (-1)), (12, cI (-4))] 0]
    let b1Rows : List SparseRow := [
      -- (an0=1, am1=0, ae1=4, ae2=8, aerem=7, ad=0, aL=3/2)
      mkStat [(10, cI 1), (17, cI (-1)), (1, cI 1), (2, cI 3), (4, cI (-3)), (0, cI (-1)), (14, cI (-5)), (15, cI (-11)), (16, cI (-7))] 0,
      -- (an0=1, am1=0, ae1=4, ae2=5, aerem=3, ad=0, aL=2)
      mkStat [(10, cI 1), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI (-1)), (4, cI (-4)), (0, cI (-1)), (14, cI (-5)), (15, cI (-8)), (16, cI (-3))] 0
    ]
    let rB : List SparseRow :=
      if bCase == 0 then -- B1_D2_holds
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(10, cI 1), (17, cI 1), (1, cI (-1)), (2, cI (-3)), (3, cI (-7)), (4, cI (-4)), (0, cI (-1)), (9, cI (-5)), (14, cI (-2)), (15, cI (-2)), (16, cI (-2))] 0,
         mkStat [(10, cI (-1)), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 7), (4, cI 4), (0, cI 1), (9, cI 5), (14, cI 2), (15, cI 2), (16, cI 2)] 0,
         mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (10, cI 1), (ic, cH 1), (9, cI 4)] 14,
         mkStat [(1, cI 3), (2, cI 3), (3, cI 3), (14, cI (-3)), (15, cI (-3)), (16, cI (-2)), (18, cI (-2)), (17, cI (-1))] 0] ++ b1Rows
      else if bCase == 1 then -- B1_D2_fail
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(10, cI 1), (17, cI 1), (1, cI (-1)), (2, cI (-3)), (3, cI (-7)), (4, cI (-4)), (0, cI (-1)), (9, cI (-5)), (14, cI (-2)), (15, cI (-2)), (16, cI (-2))] 0,
         mkStat [(10, cI (-1)), (17, cI (-1)), (1, cI 1), (2, cI 3), (3, cI 7), (4, cI 4), (0, cI 1), (9, cI 5), (14, cI 2), (15, cI 2), (16, cI 2)] 0,
         mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (10, cI (-1)), (ic, cH (-1)), (9, cI (-4))] (-14)]
      else if bCase == 2 then -- B2_ODE_holds
        [mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (9, cI (-5)), (11, cI (-2))] (-12),
         mkStat [(1, cI 2), (2, cI 3), (3, cI 3), (14, cI (-2)), (15, cI (-3)), (16, cI (-1)), (17, cI (-1))] 0] ++ b1Rows
      else if bCase == 3 then -- B2_ODE_fail
        [mkStat [(0, cI (-6)), (1, cI (-4)), (14, cI (-2)), (15, cI (-6)), (9, cI (-5)), (11, cI (-2))] (-12),
         mkStat [(9, cI 4), (0, cI (-8)), (1, cI (-3)), (14, cI (-5)), (15, cI (-11)), (16, cI (-8)), (10, cI (-2)), (17, cI (-1)), (2, cI 3), (3, cI 3)] 0]
      else if bCase == 4 then -- B2_W2b_ODE_holds
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(17, cI (-1)), (10, cI (-1)), (1, cI 2), (2, cI 4), (3, cI 4), (14, cI (-2)), (15, cI (-4))] 0,
         mkStat [(1, cI 2), (2, cI 3), (3, cI 3), (14, cI (-2)), (15, cI (-3)), (16, cI (-1)), (17, cI (-1))] 0] ++ b1Rows
      else -- bCase == 5: B2_W2b_ODE_fail
        [mkStat [(0, cI 6), (1, cI 4), (14, cI 2), (15, cI 6), (9, cI 5), (11, cI 2)] 12,
         mkStat [(17, cI (-1)), (10, cI (-1)), (1, cI 2), (2, cI 4), (3, cI 4), (14, cI (-2)), (15, cI (-4))] 0,
         mkStat [(9, cI 4), (0, cI (-8)), (1, cI (-3)), (14, cI (-5)), (15, cI (-11)), (16, cI (-8)), (10, cI (-2)), (17, cI (-1)), (2, cI 3), (3, cI 3)] 0]
    (rCore ++ rR ++ rT ++ rB, eq0 ++ eqR)

def buildT4ARows (br : T4ABranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    Array SparseRow × Array SparseRow :=
  let ic := t4aNumVars br - 1
  let (ubB, eqB) := baseT4Rows ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS, eqS) := t4aStaticRows br
  ((ubB ++ ubS).toArray, (eqB ++ eqS).toArray)

/-! ### Part 2: Table 4B (84 `K ≠ 0` branches, `nv = 49, ic = 48`) -/

/-- Branch tag for Table 4B (`2 × 2 × 3 × 7 = 84` branches):
- `rGt`: `false = "r<=d+0.5"`, `true = "r> d+0.5"`
- `vCancel`: `false = "V_no_cancel"`, `true = "V_cancel"`
- `q1Case`: `0 = "D8g0"`, `1 = "D4r2g2"`, `2 = "r4g4"`
- `odeCase`:
  `0 = "ODE_holds_B1h"`, `1 = "ODE_holds_W2a1"`, `2 = "ODE_holds_W2a2"`, `3 = "ODE_holds_W2b"`,
  `4 = "ODE_fail_B1h"`, `5 = "ODE_fail_W2a"`, `6 = "ODE_fail_W2b"` -/
structure T4BBranch where
  rGt : Bool
  vCancel : Bool
  q1Case : Nat
  odeCase : Nat
  deriving Repr, DecidableEq

/-- Exact STEP15 row constructor (inputs scaled by 2 to stay pure `ℤ`!), matching
`gen_exact_master_6401.add_r15` bit-for-bit!
`mode`: `0 = "diff"`, `1 = "c04_w2a1"`, `2 = "c04_w2a2"`. -/
def mkR15 (r2 : Array ℤ) (mode : Nat) : SparseRow :=
  let am0   := r2[0]! ; let amb   := r2[1]! ; let am1  := r2[2]! ; let am2   := r2[3]! ; let ak3  := r2[4]!
  let amL0  := r2[5]! ; let amu1  := r2[6]! ; let amuO := r2[7]! ; let alam  := r2[8]! ; let adin := r2[9]!
  let admL  := r2[10]!; let adoth := r2[11]!; let aL0  := r2[12]!; let aa1   := r2[13]!; let aLnoU := r2[14]!
  -- Each raw coefficient is (value / 2), except col 9 which is -(1/2)*aa1 = -(aa1_2 / 4)!
  let base : List (Nat × Int) := [
    (0, cH (-am0)), (1, cH (-am0)), (18, cH (am0 - am1)), (26, cH (-amb)),
    (2, cH (-am2)), (19, cH am2), (3, cH (-am2)), (20, cH (am2 - ak3)),
    (27, cH (-amL0)), (34, cH (amL0 - admL + adoth)),
    (39, cH (amuO - amu1)), (29, cH (-amuO)),
    (16, cH (-alam)), (31, cH (adoth - adin)), (17, cH (aa1 - adoth)),
    (21, cH (-2 * aL0 + 2 * aLnoU)), (4, cH (-2 * aLnoU)), (9, cQ (-aa1))
  ]
  let extra : List (Nat × Int) × ℤ :=
    if mode == 0 then ([(11, cI 1), (30, cI (-1))], 0)
    else if mode == 1 then ([(11, cI 2), (13, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)], -12)
    else ([(11, cI 1), (12, cI (-1)), (10, cI 2), (13, cI (-2))], -16)
  -- Note: accumDualCols sums duplicate keys identically to merging them, and 16/9/17 only appear twice in mode 1!
  mkStat ((base ++ extra.1).filter fun p => p.2 != 0) extra.2 true

def row0A_2   : Array ℤ := #[2, 4, 0, -11, -4, -10, 0, 11, 6, 6, -4, 1, -2, 0, -2]
def row0C0_2  : Array ℤ := #[2, 7, 0, -8, -10, -13, 2, 10, 9, 2, -16, 2, -5, 0, -5]
def row0C1_2  : Array ℤ := #[2, 3, 0, -8, -2, -9, 2, 10, 5, 10, -16, 2, -1, 0, -1]
def rowC04_2  : Array ℤ := #[8, 8, 0, -8, -8, -8, 0, 8, 8, 8, 0, 8, -4, 0, -4]

/-- Static `(ubExtra, eqExtra)` rows for each of the 84 Table 4B branches, matching
`gen_exact_master_6401.build_exact_K_rows` row-for-row! -/
def t4bStaticRows (br : T4BBranch) : List SparseRow × List SparseRow :=
  let ic := 48
  let eqCore : List SparseRow := [
    mkEq [(44, cI 1), (45, cI 1), (31, cI (-1))],
    mkEq [(46, cI 1), (47, cI 1), (34, cI (-1))],
    mkEq [(2, cI 1), (19, cI (-1)), (3, cI 2), (20, cI (-1)), (4, cI 1), (25, cI 1), (10, cI (-1))],
    mkEq [(18, cI 1), (34, cI 1), (35, cI (-1))],
    mkEq [(0, cI 1), (1, cI 1), (18, cI (-1)), (2, cI 1), (19, cI (-1)), (3, cI 1), (20, cI (-1)), (28, cI (-1))],
    mkEq [(0, cI 1), (1, cI 1), (2, cI 1), (19, cI (-1)), (3, cI 1), (20, cI (-1)), (26, cI 1), (37, cI (-1))],
    mkEq [(19, cI 1), (20, cI 1), (26, cI 1), (27, cI (-1)), (29, cI 1), (13, cI (-1))],
    mkEq [(10, cI 2), (19, cI 1), (20, cI 1), (26, cI (-1)), (30, cI 1), (12, cI (-1))],
    mkEq [(12, cI 1), (10, cI (-2)), (13, cI 2), (19, cI (-3)), (20, cI (-3)), (34, cI 3), (35, cI (-1)), (36, cI (-1))],
    mkEq [(33, cI 1), (32, cI 1), (3, cI 2), (20, cI (-1)), (4, cI 2), (38, cI 1), (11, cI (-1))],
    mkEq [(41, cI 1), (42, cI 1), (43, cI 1), (21, cI (-1))]
  ]
  let ubCore : List SparseRow := [
    mkStat [(44, cI 1), (46, cI 1), (19, cI (-1))] 0 false,
    mkStat [(45, cI 1), (47, cI 1), (20, cI (-1))] 0 false,
    mkStat [(18, cI 1), (1, cI (-1))] 0 false,
    mkStat [(19, cI 1), (2, cI (-1))] 0 false,
    mkStat [(20, cI 1), (3, cI (-1))] 0 false,
    mkStat [(21, cI 1), (4, cI (-1))] 0 false,
    mkStat [(22, cI 1), (18, cI (-1))] 0 false,
    mkStat [(22, cI 1), (6, cI (-1))] 0 false,
    mkStat [(6, cI 1), (22, cI (-1)), (1, cI (-1)), (18, cI 1)] 0 false,
    mkStat [(23, cI 1), (19, cI (-1))] 0 false,
    mkStat [(23, cI 1), (7, cI (-1))] 0 false,
    mkStat [(7, cI 1), (23, cI (-1)), (2, cI (-1)), (19, cI 1)] 0 false,
    mkStat [(24, cI 1), (20, cI (-1))] 0 false,
    mkStat [(24, cI 1), (8, cI (-1))] 0 false,
    mkStat [(8, cI 1), (24, cI (-1)), (3, cI (-1)), (20, cI 1)] 0 false,
    mkStat [(6, cI 2), (22, cI (-1)), (7, cI 4), (23, cI (-1)), (8, cI 6), (24, cI (-1)), (ic, cH (-1))] (-2),
    mkStat [(26, cI 1), (25, cI (-1))] 0 false,
    mkStat [(26, cI 1), (27, cI 1), (19, cI (-1)), (20, cI (-1))] 0 false,
    mkStat [(27, cI 1), (16, cI (-1))] 0,
    mkStat [(17, cI 1), (9, cH (-1))] 0,
    mkStat [(31, cI 1), (32, cI 1), (33, cI 1), (34, cI 1), (17, cI (-1))] 0 false,
    mkStat [(33, cI 1), (0, cI (-1))] 0 false,
    mkStat [(32, cI 1), (18, cI (-1))] 0 false,
    mkStat [(34, cI 1), (27, cI (-1))] 0 false,
    mkStat [(27, cI 1), (43, cI 2), (16, cI (-1))] 0,
    mkStat [(39, cI 1), (32, cI 1), (18, cI (-1))] 0 false,
    mkStat [(39, cI 1), (40, cI 1), (29, cI (-1))] 0 false,
    mkStat [(20, cI 2), (31, cI (-2)), (34, cI (-2)), (26, cI (-1)), (41, cI 2), (43, cI 2), (16, cI (-1)), (40, cI (-1))] 0,
    mkStat [(33, cI 1), (32, cI 1), (27, cI 2), (34, cI (-2)), (30, cI (-1))] 0,
    mkStat [(33, cI 1), (18, cI 1), (39, cI (-1)), (27, cI 2), (34, cI (-2)), (30, cI (-1))] 0,
    mkStat [(33, cI 1), (32, cI 1), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (12, cI (-1))] 0,
    mkStat [(31, cI 3), (32, cI 1), (33, cI 1), (34, cI 1), (11, cI (-1))] 0,
    mkStat [(44, cI 3), (46, cI 1), (32, cI 1), (33, cI 1), (3, cI 2), (20, cI (-1)), (4, cI 2), (11, cI (-1))] 0,
    mkStat [(33, cI 4), (32, cI 3), (44, cI 12), (46, cI 2), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(33, cI 4), (32, cI 3), (44, cI 20), (46, cI 10), (25, cI (-8)), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(12, cI 1), (10, cI (-2)), (17, cI 4), (13, cI 10), (16, cI 8), (11, cI (-1)), (ic, cI (-4))] (-40),
    mkStat [(33, cI 4), (32, cI 3), (44, cI 12), (46, cI 2), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (16, cI (-8)), (13, cI (-10))] 0,
    mkStat [(33, cI 4), (32, cI 3), (44, cI 20), (46, cI 10), (25, cI (-8)), (1, cI 4), (18, cI (-3)), (2, cI 16), (19, cI (-5)), (3, cI 34), (20, cI (-5)), (4, cI 18), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (16, cI (-8)), (13, cI (-10))] 0,
    mkStat [(33, cI 4), (32, cI 3), (18, cI 1), (19, cI 3), (20, cI 3), (3, cI 2), (4, cI 2), (10, cI 2), (17, cI (-4)), (12, cI (-1)), (13, cI (-2))] 0,
    mkStat [(1, cI 1), (18, cI (-1)), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (16, cI (-1)), (13, cI (-1))] 0,
    mkStat [(31, cI 2), (34, cI 1), (27, cI 1), (2, cI 1), (19, cI (-1)), (3, cI 3), (20, cI (-1)), (4, cI 2), (10, cI (-1)), (16, cI (-1))] 0,
    mkStat [(11, cI 1), (ic, cH (-1))] (-10),
    mkStat [(2, cI 1), (3, cI 2), (4, cI 1), (10, cI 1), (12, cI (-1))] 0,
    mkStat [(12, cI 1), (ic, cH (-1))] (-6),
    mkStat [(9, cH 5), (17, cI (-2)), (10, cI 1), (16, cI 1), (11, cH (-1)), (12, cH (-1))] 0,
    mkStat [(9, cH 1), (10, cI 1), (16, cI 1), (14, cI 2), (17, cI (-2)), (12, cH (-1)), (ic, cQ (-1))] (-1),
    mkStat [(14, cI 5), (10, cI 2), (16, cI 2), (17, cI (-4)), (ic, cI (-1))] (-6),
    mkStat [(22, cI 1), (23, cI 1), (24, cI 1), (15, cI (-1))] 0
  ]
  let (ubR, eqR) : List SparseRow × List SparseRow :=
    if !br.rGt then ([mkStat [(9, cI (-1)), (14, cI 1)] 2, mkStat [(9, cI (-1)), (15, cI 1)] 2], [])
    else ([mkStat [(9, cI 1), (14, cI (-1))] (-2)], [mkEq [(14, cI 1), (15, cI (-1))]])
  let (ubV, eqV) : List SparseRow × List SparseRow :=
    if !br.vCancel then
      ([mkStat [(9, cH 1), (11, cH (-1)), (13, cI 1), (16, cI 1), (ic, cQ (-1))] (-1),
        mkStat [(13, cI 2), (16, cI 2), (15, cI 1), (ic, cI (-1))] (-10)], [])
    else ([], [mkEq [(13, cI 1), (9, cI (-1)), (10, cI (-1)), (14, cI (-1)), (17, cI 2)]])
  let ubQ1 : List SparseRow :=
    if br.q1Case == 0 then [mkStat [(9, cI (-4)), (17, cI 4), (10, cI (-2)), (12, cI 1), (13, cI 2), (ic, cH (-1))] (-2)]
    else if br.q1Case == 1 then [mkStat [(9, cI (-2)), (17, cI 4), (10, cI (-2)), (13, cI 2), (14, cI (-2))] 0]
    else [mkStat [(10, cI (-2)), (17, cI 4), (11, cI (-1)), (12, cI 1), (13, cI 2), (14, cI (-4))] 0]
  let (ubODE, eqODE) : List SparseRow × List SparseRow :=
    if br.odeCase < 4 then
      let u0 : List SparseRow := [
        mkStat [(1, cI 1), (32, cI (-1)), (2, cI 2), (19, cI (-1)), (3, cI 4), (20, cI (-1)), (4, cI 2), (16, cI (-1)), (13, cI (-1))] 0,
        mkStat [(1, cI 1), (27, cI 1), (32, cI (-1)), (16, cI (-1)), (29, cI (-1))] 0,
        mkR15 row0A_2 0
      ]
      if br.odeCase == 0 then -- ODE_holds_B1h
        (u0 ++ [mkR15 row0C0_2 0, mkR15 row0C1_2 0],
         [mkEq [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))]])
      else if br.odeCase == 1 then -- ODE_holds_W2a1
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4,
                mkR15 rowC04_2 1], [])
      else if br.odeCase == 2 then -- ODE_holds_W2a2
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4,
                mkR15 rowC04_2 2], [])
      else -- ODE_holds_W2b
        (u0 ++ [mkStat [(37, cI (-1)), (11, cI (-1)), (30, cI (-1))] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
    else
      let u0 : List SparseRow := [
        mkStat [(9, cI 2), (17, cI (-4)), (44, cI 4), (32, cI 4), (34, cI 4), (33, cI 5),
                (0, cI (-2)), (1, cI (-2)), (18, cI 2), (3, cI 2), (4, cI 6),
                (36, cI (-1)), (35, cI (-2)), (11, cI (-2))] 0
      ]
      if br.odeCase == 4 then -- ODE_fail_B1h
        (u0 ++ [mkR15 row0C0_2 0, mkR15 row0C1_2 0],
         [mkEq [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))]])
      else if br.odeCase == 5 then -- ODE_fail_W2a
        (u0 ++ [mkStat [(37, cI (-2)), (16, cI (-2)), (9, cI (-5)), (17, cI 4)] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
      else -- ODE_fail_W2b
        (u0 ++ [mkStat [(37, cI (-1)), (11, cI (-1)), (30, cI (-1))] (-4),
                mkStat [(37, cI 1), (16, cI 2), (9, cI 5), (17, cI (-4)), (11, cI (-1)), (30, cI (-1))] 4], [])
  (ubCore ++ ubR ++ ubV ++ ubQ1 ++ ubODE, eqCore ++ eqR ++ eqV ++ eqODE)

def buildT4BRows (br : T4BBranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : Nat) :
    Array SparseRow × Array SparseRow :=
  let (ubB, eqB) := baseT4Rows 48 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS, eqS) := t4bStaticRows br
  ((ubB ++ ubS).toArray, (eqB ++ eqS).toArray)

/-! ### Part 3: Bin-level bucket-ladder checker (`checkT4Bin`) -/

/-- One bin `[cLo, cHi]` covered by a contiguous partition of `g ∈ [0, 1]` into buckets! -/
structure T4BinCert where
  cLoNum : Nat
  cLoDen : Nat
  cHiNum : Nat
  cHiDen : Nat
  buckets : List T4BucketCert
  deriving Repr



end B6401T4Rows
end ProximityPrize.SubmissionBinaryLower

end Merged_B6401T4Rows

-- merged module B6401T4Grid
section Merged_B6401T4Grid

set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Universal Standardized 5-Bucket Table 4 Grid Checker & Soundness (`B6401T4Grid`)

Every bin across ALL 120 Table 4 branches (`B6401CertsT4a`, `B6401CertsT4b1`, `B6401CertsT4b2`)
strictly uses either:
1. The single trivial bucket `[0/1, 1/1]` (`SINGLE`), OR
2. The universal 5-bucket grid `STD5 = [(0, 1/100), (1/100, 3/100), (3/100, 3/50), (3/50, 1/10), (1/10, 1)]`.

Because every branch's bucket at slot `r ∈ Fin 5` is bounded by the uniform per-slot cap
`(STD5_C1 r, STD5_C0 r, STD5_Q2 r)` whose sum across `r = 0..4` is `< 2^64` even for two `(1+1)`
Table 4 factors (`c1 * 3850 + 2 * c0 < 1.826e19 < 1.844e19`), `B6401FactorBound` can mix ANY
combination of the 120 branches across `z ∈ S_clean` with zero algebraic `Z`-specialization proofs!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401T4Grid

open B6401Params B6401IntFarkas B6401T4Rows

def T4_START_N : Nat := 5 * wY - 1
def T4_START_D : Nat := wY
def T4_END_N : Nat := 28
def T4_END_D : Nat := 5

def SINGLE_C1 : Nat := 568181562293398
def SINGLE_C0 : Nat := 14826852660816514
def SINGLE_Q2 : Nat := 2217152712661728740

/-- Exact universal 5-bucket grid `(loGNum, loGDen, hiGNum, hiGDen)` for `r ∈ Fin 5`. -/
def std5Bounds : Fin 5 → Nat × Nat × Nat × Nat
  | ⟨0, _⟩ => (0, 1, 1, 100)
  | ⟨1, _⟩ => (1, 100, 3, 100)
  | ⟨2, _⟩ => (3, 100, 3, 50)
  | ⟨3, _⟩ => (3, 50, 1, 10)
  | ⟨4, _⟩ => (1, 10, 1, 1)

def std5C1 : Fin 5 → Nat
  | ⟨0, _⟩ => 1831831292304511
  | ⟨1, _⟩ => 2062802537751712
  | ⟨2, _⟩ => 691225347295235
  | ⟨3, _⟩ => 27125133064475
  | ⟨4, _⟩ => 18731711645034

def std5C0 : Fin 5 → Nat
  | ⟨0, _⟩ => 86105259530173353
  | ⟨1, _⟩ => 94353836948897909
  | ⟨2, _⟩ => 31181839677614463
  | ⟨3, _⟩ => 720781716071225
  | ⟨4, _⟩ => 474989838930275

def std5Q2 : Fin 5 → Nat
  | ⟨0, _⟩ => 7224760994135413703
  | ⟨1, _⟩ => 8130497443628658756
  | ⟨2, _⟩ => 2723581265697445768
  | ⟨3, _⟩ => 105873325238714493
  | ⟨4, _⟩ => 73067066488101832

def T4_C1_SUM : Nat := 4631716022060967
def T4_C0_SUM : Nat := 212836707711687225
def T4_Q2_SUM : Nat := 18257780095188334552

lemma single_le_sum : SINGLE_C1 ≤ T4_C1_SUM ∧ SINGLE_C0 ≤ T4_C0_SUM ∧ SINGLE_Q2 ≤ T4_Q2_SUM := by decide +kernel

/-- Check one bucket against expected `(loN, loD, hiN, hiD)` and per-slot `(c1Cap, c0Cap, q2Cap)`. -/
def checkGridBucket (nv : Nat)
    (rowBuilder : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Array SparseRow × Array SparseRow)
    (cLoNum cLoDen cHiNum cHiDen loN loD hiN hiD c1Cap c0Cap q2Cap : Nat) (b : T4BucketCert) : Bool :=
  (b.loGNum == loN) && (b.loGDen == loD) && (b.hiGNum == hiN) && (b.hiGDen == hiD) &&
  let (ub, eq) := rowBuilder cLoNum cLoDen cHiNum cHiDen loN loD hiN hiD
  checkT4Bucket nv ub eq cLoNum cLoDen cHiNum cHiDen b &&
  (b.m == 0 ||
    (b.cap1.c1Bkt ≤ c1Cap && b.cap1.c0Bkt ≤ c0Cap && b.cap2.c1Bkt * 3850 + b.cap2.c0Bkt ≤ q2Cap))

/-- Check that a `T4BinCert` uses either `SINGLE` (`[0/1, 1/1]`) OR the exact universal `STD5` 5-bucket grid,
with every bucket passing `checkT4Bucket` and its universal per-slot cap! -/
def checkT4GridBin (nv : Nat)
    (rowBuilder : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Array SparseRow × Array SparseRow)
    (bin : T4BinCert) : Bool :=
  match bin.buckets with
  | [b] =>
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        0 1 1 1 SINGLE_C1 SINGLE_C0 SINGLE_Q2 b
  | [b0, b1, b2, b3, b4] =>
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        0 1 1 100 (std5C1 0) (std5C0 0) (std5Q2 0) b0 &&
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        1 100 3 100 (std5C1 1) (std5C0 1) (std5Q2 1) b1 &&
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        3 100 3 50 (std5C1 2) (std5C0 2) (std5Q2 2) b2 &&
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        3 50 1 10 (std5C1 3) (std5C0 3) (std5Q2 3) b3 &&
      checkGridBucket nv rowBuilder bin.cLoNum bin.cLoDen bin.cHiNum bin.cHiDen
        1 10 1 1 (std5C1 4) (std5C0 4) (std5Q2 4) b4
  | _ => false

/-- Check that a list of `T4BinCert`s contiguously covers `[startN/startD, endN/endD]` and every bin
passes `checkT4GridBin`! -/
def checkT4GridBranch (nv : Nat)
    (rowBuilder : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Array SparseRow × Array SparseRow)
    (startN startD endN endD : Nat) (bins : List T4BinCert) : Bool :=
  let rec go (curN curD : Nat) : List T4BinCert → Bool
    | [] => curN * endD == endN * curD
    | bin :: rest =>
      if bin.cLoDen == 0 || bin.cHiDen == 0 then false
      else if curN * bin.cLoDen != bin.cLoNum * curD then false
      else if !checkT4GridBin nv rowBuilder bin then false
      else go bin.cHiNum bin.cHiDen rest
  go startN startD bins

/-! ### Soundness Lemmas -/

lemma checkGridBucket_spec {nv : Nat}
    {rowBuilder : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Array SparseRow × Array SparseRow}
    {cLoNum cLoDen cHiNum cHiDen loN loD hiN hiD c1Cap c0Cap q2Cap : Nat} {b : T4BucketCert}
    (h : checkGridBucket nv rowBuilder cLoNum cLoDen cHiNum cHiDen loN loD hiN hiD c1Cap c0Cap q2Cap b = true) :
    b.loGNum = loN ∧ b.loGDen = loD ∧ b.hiGNum = hiN ∧ b.hiGDen = hiD ∧
    (let rows := rowBuilder cLoNum cLoDen cHiNum cHiDen loN loD hiN hiD
     checkT4Bucket nv rows.1 rows.2 cLoNum cLoDen cHiNum cHiDen b = true) ∧
    (b.m = 0 ∨ (b.cap1.c1Bkt ≤ c1Cap ∧ b.cap1.c0Bkt ≤ c0Cap ∧ b.cap2.c1Bkt * 3850 + b.cap2.c0Bkt ≤ q2Cap)) := by
  unfold checkGridBucket at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rcases h6 with hm0 | ⟨⟨hc1, hc0⟩, hq2⟩
  · exact Or.inl hm0
  · exact Or.inr ⟨hc1, hc0, hq2⟩


/-- Any `cVal ∈ [startN/startD, endN/endD]` belongs to some bin `bin ∈ bins` passing `checkT4GridBin`! -/
theorem exists_bin_of_checkT4GridBranch {nv : Nat}
    {rowBuilder : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Array SparseRow × Array SparseRow}
    {startN startD endN endD : Nat} {bins : List T4BinCert}
    (hstartD : 0 < startD) (hendD : 0 < endD)
    (hstart_lt : startN * endD < endN * startD)
    (hchk : checkT4GridBranch nv rowBuilder startN startD endN endD bins = true)
    (cVal : ℚ)
    (hlo : (startN : ℚ) / (startD : ℚ) ≤ cVal) (hhi : cVal ≤ (endN : ℚ) / (endD : ℚ)) :
    ∃ bin ∈ bins,
      0 < bin.cLoDen ∧ 0 < bin.cHiDen ∧
      (bin.cLoNum : ℚ) / (bin.cLoDen : ℚ) ≤ cVal ∧ cVal ≤ (bin.cHiNum : ℚ) / (bin.cHiDen : ℚ) ∧
      checkT4GridBin nv rowBuilder bin = true := by
  have hgo : ∀ (L : List T4BinCert) (curN curD : Nat), 0 < curD →
      checkT4GridBranch.go nv rowBuilder endN endD curN curD L = true →
      ((curN : ℚ) / (curD : ℚ) < cVal ∨ ((curN : ℚ) / (curD : ℚ) = cVal ∧ L ≠ [])) →
      ∃ bin ∈ L,
        0 < bin.cLoDen ∧ 0 < bin.cHiDen ∧
        (bin.cLoNum : ℚ) / (bin.cLoDen : ℚ) ≤ cVal ∧ cVal ≤ (bin.cHiNum : ℚ) / (bin.cHiDen : ℚ) ∧
        checkT4GridBin nv rowBuilder bin = true := by
    intro L
    induction L with
    | nil =>
        intro curN curD hcurD h hcur
        unfold checkT4GridBranch.go at h
        have heq : curN * endD = endN * curD := beq_iff_eq.mp h
        have hrat : (curN : ℚ) / (curD : ℚ) = (endN : ℚ) / (endD : ℚ) := by
          have hcQ : (curD : ℚ) ≠ 0 := by exact_mod_cast hcurD.ne'
          have heQ : (endD : ℚ) ≠ 0 := by exact_mod_cast hendD.ne'
          rw [div_eq_div_iff hcQ heQ]; exact_mod_cast heq
        rcases hcur with hlt | ⟨_, hne⟩
        · linarith
        · exact absurd rfl hne
    | cons bin rest ih =>
        intro curN curD hcurD h hcur
        unfold checkT4GridBranch.go at h
        by_cases h1 : (bin.cLoDen == 0 || bin.cHiDen == 0) = true
        · rw [if_pos h1] at h; cases h
        rw [if_neg h1] at h
        by_cases h2 : (curN * bin.cLoDen != bin.cLoNum * curD) = true
        · rw [if_pos h2] at h; cases h
        rw [if_neg h2] at h
        by_cases h3 : (!checkT4GridBin nv rowBuilder bin) = true
        · rw [if_pos h3] at h; cases h
        rw [if_neg h3] at h
        have hloD : 0 < bin.cLoDen := by by_contra h0; simp [show bin.cLoDen = 0 by omega] at h1
        have hhiD : 0 < bin.cHiDen := by by_contra h0; simp [show bin.cHiDen = 0 by omega] at h1
        have hcross : curN * bin.cLoDen = bin.cLoNum * curD := by
          by_contra hne
          have : (curN * bin.cLoDen != bin.cLoNum * curD) = true := bne_iff_ne.mpr hne
          exact h2 this
        have hbin_ok : checkT4GridBin nv rowBuilder bin = true := by
          cases hb : checkT4GridBin nv rowBuilder bin
          · simp [hb] at h3
          · rfl
        have hlo_eq : (curN : ℚ) / (curD : ℚ) = (bin.cLoNum : ℚ) / (bin.cLoDen : ℚ) := by
          have h1Q : (curD : ℚ) ≠ 0 := by exact_mod_cast hcurD.ne'
          have h2Q : (bin.cLoDen : ℚ) ≠ 0 := by exact_mod_cast hloD.ne'
          rw [div_eq_div_iff h1Q h2Q]; exact_mod_cast hcross
        have hcur_le : (bin.cLoNum : ℚ) / (bin.cLoDen : ℚ) ≤ cVal := by
          rw [← hlo_eq]; rcases hcur with hlt | ⟨heq, _⟩ <;> linarith
        rcases le_or_gt cVal ((bin.cHiNum : ℚ) / (bin.cHiDen : ℚ)) with hle | hgt
        · exact ⟨bin, List.mem_cons_self, hloD, hhiD, hcur_le, hle, hbin_ok⟩
        · obtain ⟨b', hb', h1', h2', h3', h4', h5'⟩ := ih bin.cHiNum bin.cHiDen hhiD h (Or.inl hgt)
          exact ⟨b', List.mem_cons_of_mem _ hb', h1', h2', h3', h4', h5'⟩
  have hne : bins ≠ [] := by
    rintro rfl
    unfold checkT4GridBranch checkT4GridBranch.go at hchk
    have heq : startN * endD = endN * startD := beq_iff_eq.mp hchk
    omega
  exact hgo bins startN startD hstartD hchk (lt_or_eq_of_le hlo |>.elim Or.inl fun h => Or.inr ⟨h, hne⟩)

end B6401T4Grid
end ProximityPrize.SubmissionBinaryLower

end Merged_B6401T4Grid
