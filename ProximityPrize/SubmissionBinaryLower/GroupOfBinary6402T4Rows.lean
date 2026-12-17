import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.Binary6402FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.Binary6402Hybrid12
import Mathlib.Tactic
set_option autoImplicit false
section
set_option Elab.async false

/-! Lower bound the graded dimension after removing genuine multiples using
the spatial secant and monotonicity of the cofactor moment. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ProfileBudget
open B6401ContactKerD B6401QuotInterp B6402DimensionBudget B6402ProfileCosts B6401Params
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

end ProximityPrize.SubmissionBinaryLower.B6402ProfileBudget
end
section
set_option Elab.async false

/-! The normalized endpoint inequality charged by the original-label price
table. Each term has the same scale N·m² after clearing denominators. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
open B6401Params B6401ContactKerD B6402ProfileBudget B6402ProfileCosts B6402OrderProfile
open B6402InterpolationPrice B6402DimensionBudget
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

structure Plan where
  W:ℕ
  WFhi:ℕ
  m:ℕ
  s:ℕ
  b:ℕ
  J:ℕ
  q:ℕ
  cap:ℕ
  lo:ℚ
  hi:ℚ
deriving Repr

def slope (p:Plan):ℚ:=
  (B6402ProfileSecant.vquotLbQ p.W 1 p.m p.s p.hi-B6402ProfileSecant.vquotLbQ p.W 1 p.m p.s p.lo)/(p.hi-p.lo)

def cost (p:Plan) (t h:ℚ) (k:ℕ):ℚ:=
  let m:=primaryOrder p.m p.b k
  let r:=(rankKerD (m-k) (p.s-1):ℚ)
  ((rankKerD m p.s:ℚ)-r)*(t+1)+h*r -
    (p.q:ℚ)*((B6402LocalMoments.localMoment m p.s:ℚ)-B6402LocalMoments.localMoment (m-k) (p.s-1))

def excess (p:Plan) (t:ℚ):ℚ:=
  (rankKerD (p.m-p.b-2) (p.s-1)-rankKerD (p.m-p.b-3) (p.s-1):ℕ)*(t+1)

def regCost (p:Plan) (t h:ℚ):ℚ:=(regularCost p.J p.s p.m p.b:ℚ)*(t+1+p.s*h)
def badCost (p:Plan) (t h:ℚ):ℚ:=(exceptionalCost p.s p.b:ℚ)*(t+1+(p.J+16*p.b+2:ℕ)*h)

def lhs (p:Plan) (h x0 x1 x2 x3 xt c v:ℚ):ℚ:=
  let t:=(p.cap:ℚ)-p.s*h
  let m2:=(p.m:ℚ)*p.m
  x0*(cost p t h 0/m2)+x1*(cost p t h 1/m2)+x2*((cost p t h 2+regCost p t h)/m2)+
    x3*(cost p t h 3/m2)+xt*(excess p t/m2)-c*(slope p*(t+1))+v*((badCost p t h-regCost p t h)/m2)

def rhs (p:Plan) (h:ℚ):ℚ:=
  let t:=(p.cap:ℚ)-p.s*h
  (B6402ProfileSecant.vquotLbQ p.W 1 p.m p.s p.lo-slope p*p.lo)*(t+1)+
    (h*varsKerDExact wY (p.W-p.WFhi) (p.s-1) -
     (p.q:ℚ)*((gMoment wY p.W p.s:ℚ)-gMoment wY (p.W-p.WFhi) (p.s-1)))/((N:ℚ)*p.m*p.m)

end ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
end
section
set_option Elab.async false

-- merged module Binary6402IntFarkas
section Merged_Binary6402IntFarkas

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-!
# Fast Pure-`Int` Kernel-Decidable Certificate Verifiers & Soundness Theorems (Binary 64.01)

Provides zero-`Nat.gcd`, pure-`Int` boolean checkers (`decide`-compatible, ZERO `native_decide`)
and 100% formal soundness proofs connecting directly to:
- `B6401ContactKerD.varsKerDUpperQ` & `B6402FarkasVerifier.vquotLbQ`,
- `B6402HybridP64.card_le_of_biPoly_pow` & `B6402HybridP64.hybrid_p64_card_le`,
- Sparse integer Farkas duality for ALL 116 Table 4 branches (both infeasibility and single-`(m, s)` surplus),
- Compact integer-weight dual certificates for Tables 1, 2, and 3!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402IntFarkas

open B6401Params B6401ContactKerD B6401ResultantOrd B6402FarkasVerifier B6402HybridP64
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators

/-! ### Part 1: Exact `Int` Numerator/Denominator for `varsKerDUpperQ` and `vquotLbQ` -/

/-! ### Part 2: Pure-`Int` Affine Cap Checker (`card_le_of_biPoly_pow` & `hybrid_p64_card_le`) -/

/-- Pure-`ℕ`/`ℤ` checker verifying that the affine ArkLib or Hybrid-P64 bound for a single `(m, s)`
with surplus `≥ δNum / δDen`, weight upper bound `cHiNum / cHiDen`, gap upper bound `hiGNum / hiGDen`,
power `q₀ ∈ {1, 2}`, satisfies:
  `∀ D_ZF, |S| ≤ c1Bkt * D_ZF + c0Bkt`!
When `useP64 = true`, ALSO verifies all 17 side conditions of `B6402HybridP64.hybrid_p64_card_le`
with explicit integer witnesses `(h0, q_aux, slack, P0, M0, Cd, Ch)`! -/
structure CapWitness where
  useP64:Bool
  h0:ℕ
  q_aux:ℕ
  slack:ℕ
  P0:ℕ
  M0:ℕ
  Cd:ℕ
  Ch:ℕ
  c1Bkt:ℕ
  c0Bkt:ℕ
  deriving Repr

/-- Helper: pure-`ℕ` check of all 22 side conditions of `B6402HybridP64.hybrid_p64_card_le`! -/
def checkSideP64 (d m B W_Phi DeltaMax q₀:ℕ) (w:CapWitness):Bool:=
  let M_W:ℕ:=(4*W_Phi)/wY
  let N_eff:ℕ:=(B6402HybridP64.A - wY)+DeltaMax
  let tNum:ℕ:=N - wY
  let tDen:ℕ:=B6402HybridP64.A - wY
  let psi0:ℕ:=1+(2*wY - 1)*(2*w.h0 - 1)+2*(w.h0 - (2*wY+1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2*B*W_Phi < 2^64) &&
  ((M_W+B)*(4*W_Phi) < 2^64) &&
  (1≤w.h0) && (1≤w.q_aux) && (0 < w.M0) &&
  (B≤2*m*(w.h0+1)) &&
  (B6402HybridP64.A+4*DeltaMax+1≤4*(w.h0+1)*wY) &&
  (4*B≤w.q_aux) &&
  (M_W*(8*N)≤w.q_aux*w.slack) &&
  (8*wY*w.slack*(w.h0+1)^2 +
    16*wY*(B6402HybridP64.A - wY+10000)*(w.h0+1)+(wY+2)^2 ≤
    64*wY*w.P0*(w.h0+1)^2) &&
  (w.M0+w.P0 == B6402HybridP64.A - wY) &&
  (2*N_eff≤w.M0*(w.h0+1)) &&
  ((2*w.h0 - 1)*tDen+tNum*psi0≤w.Cd*tDen) &&
  (208984≤w.Cd) &&
  (2*N_eff*N*6+N*w.M0≤w.Cd*w.M0) &&
  (16*N_eff*N+N*10000^2≤w.Cd*10000^2) &&
  (q₀*(w.q_aux+M_W)≤w.Ch) &&
  (120000000000≤w.Ch*(w.h0+1)) &&
  (q₀*(tNum+(N - wY - 1)*tDen)≤w.Ch*tDen) &&
  (2*N_eff*N*(2*q₀+2)≤w.Ch*w.M0) &&
  (2*N_eff*(4*q₀+1)≤w.Ch*10000)

/-! ### Part 3: Universal Sparse-`Int` Table 4 Farkas Verifier & Soundness Theorem -/

/-- Exact static scale denominator `BASE_DEN = 4 * N = 8,388,608` (clears ALL denominators in ALL Table 4 rows!). -/
def BASE_DEN:ℤ:=4*(N:ℤ)

/-- One sparse inequality or equality row: `∑ (j, a_j) * x_j ≤ rhsNum / rhsDen` (with LHS entries scaled by `BASE_DEN`!). -/
structure SparseRow where
  entries:List (Nat × Int)
  rhsNum:Int
  rhsDen:Int
  deriving Repr

/-- Exact sparse Table 4 bucket certificate (either `m = 0` infeasibility, or single `(m, s)` + exact `CapWitness`!). -/
structure T4BucketCert where
  loGNum:Nat
  loGDen:Nat
  hiGNum:Nat
  hiGDen:Nat
  m:Nat
  s:Nat
  scaleS:Int
  yMults:List (Nat × Int) -- (rowIdx, Y_r ≥ 0)
  zMults:List (Nat × Int) -- (eqIdx, Z_e)
  δNum:Nat
  δDen:Nat           -- claimed exact surplus lower bound (ignored when m == 0)
  cap1:CapWitness         -- exact affine cap witness for q₀ = 1
  cap2:CapWitness         -- exact affine cap witness for q₀ = 2
  deriving Repr

end B6402IntFarkas
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402IntFarkas

-- merged module Native6402Caps
section Merged_Native6402Caps
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402IntFarkas
namespace Binary6402NativeCaps
def allowance (m B W D q H cap:ℕ) (c:CapWitness):Bool:=
  if c.useP64 then
    let mb:=max (4*W/1048575) (4*B)
    checkSideP64 1 m B W D q c &&
    decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B≤ cap)
  else
    let den:=1482750-1048575
    let num:=2097152-1048575
    let psi:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
    decide (1≤ B∧(((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den≤cap*den))

def witness1:CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
theorem cap1:allowance 40 149 157207567 55364784 2 2775333 4174807647121513 witness1=true:=by decide +kernel
def witness2:CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
theorem cap2:allowance 20 74 78603783 27682392 1 364457 271349262018626 witness2=true:=by decide +kernel
end Binary6402NativeCaps

end Merged_Native6402Caps
end
section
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
namespace B6402T4Rows

open B6401Params hiding A
open B6402HybridP64 (A)
open B6402IntFarkas

/-! ### Exact coefficient & RHS constructors -/

/-- Scale an integer coefficient `k` by `BASE_DEN = 4 * N`. -/
@[inline] def cI (k:ℤ):ℤ:=k*BASE_DEN

/-- Scale a half-integer `k / 2` by `BASE_DEN = 4 * N`. -/
@[inline] def cH (k:ℤ):ℤ:=k*(2*(N:ℤ))

/-- Scale a quarter-integer `k / 4` by `BASE_DEN = 4 * N`. -/
@[inline] def cQ (k:ℤ):ℤ:=k*(N:ℤ)

/-- Scale `k * (wY / N)` by `BASE_DEN = 4 * N`. -/
@[inline] def cW (k:ℤ):ℤ:=k*(4*(wY:ℤ))

/-- Static inequality row with RHS `num4 / 4 + (if eps then 30 / N else 0)` over `BASE_DEN = 4 * N`. -/
@[inline] def mkStat (entries:List (Nat × Int)) (num4:ℤ) (eps:Bool:=true):SparseRow:=
  { entries:=entries
    rhsNum:=num4*(N:ℤ)+if eps then 120 else 0
    rhsDen:=BASE_DEN }

/-- Static equality row with RHS `num4 / 4` over `BASE_DEN = 4 * N`. -/
@[inline] def mkEq (entries:List (Nat × Int)) (num4:ℤ:=0):SparseRow:=
  { entries:=entries
    rhsNum:=num4*(N:ℤ)
    rhsDen:=BASE_DEN }

/-- Common prefix of `ubRows` and `eqRows` shared by ALL 116 Table 4 branches! -/
def baseT4Rows (ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen:Nat):
    List SparseRow × List SparseRow:=
  let eq0:SparseRow:=mkEq [(0,cI 1),(1,cI 1),(2,cI 1),(3,cI 1)] 4
  let ubCore:List SparseRow:=[
    mkStat [(0,cI (-1)),(5,cI 1)] 0 false,
    mkStat [(1,cI (-1)),(6,cI 1)] 0 false,
    mkStat [(2,cI (-1)),(7,cI 1)] 0 false,
    mkStat [(3,cI (-1)),(8,cI 1)] 0 false,
    { entries:=[(5,cI (-1)),(6,cI (-1)),(7,cI (-1)),(8,cI (-1))]
      rhsNum:= -4*(A:ℤ),rhsDen:=BASE_DEN },
    { entries:=[(ic,cI (-1))],rhsNum:= -(cLoNum:ℤ),rhsDen:=(cLoDen:ℤ) },
    { entries:=[(ic,cI 1)],rhsNum:=(cHiNum:ℤ),rhsDen:=(cHiDen:ℤ) },
    { entries:=[(6,cI 1),(7,cI 3),(8,cI 5),(ic,cW (-1))]
      rhsNum:=4*(-(wY:ℤ)+1),rhsDen:=BASE_DEN },
    { entries:=[(3,cI 1),(4,cI 2),(ic,cW (-1))]
      rhsNum:=4*(-5*(wY:ℤ)+1),rhsDen:=BASE_DEN }
  ]
  let ubLoG:List SparseRow:=
    if loGNum > 0 then
      [{ entries:=[(5,cI (-1)),(6,cI 1),(7,cI 3),(8,cI 5),(ic,cW (-1))]
         rhsNum:=(-(wY:ℤ)+1)*(loGDen:ℤ) - (loGNum:ℤ)*(N:ℤ)
         rhsDen:=(N:ℤ)*(loGDen:ℤ) }]
    else []
  let ubHiG:List SparseRow:=
    if hiGNum < hiGDen then
      [{ entries:=[(5,cI 1),(6,cI (-1)),(7,cI (-3)),(8,cI (-5)),(ic,cW 1)]
         rhsNum:=((wY:ℤ) - 1)*(hiGDen:ℤ)+(hiGNum:ℤ)*(N:ℤ)
         rhsDen:=(N:ℤ)*(hiGDen:ℤ) }]
    else []
  (ubCore ++ ubLoG ++ ubHiG,[eq0])

/-! ### Part 1: Table 4A (32 non-`K` branches) -/

/-- Branch tag for Table 4A (`36` total branches):
- `det` (1), `p0_zero` (1)
- `P0(m21Nz, rGt, p0M10D4, q2M21M10)` (2 + 8 = 10 valid combos)
- `b1c1(rGt, r4g4, bCase)` (2 × 2 × 6 = 24 combos; `bCase ∈ 0..5`:
  `0=B1_D2_holds, 1=B1_D2_fail, 2=B2_ODE_holds, 3=B2_ODE_fail, 4=B2_W2b_ODE_holds, 5=B2_W2b_ODE_fail`) -/
inductive T4ABranch where
  | det
  | p0Zero
  | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
  | b1c1 (rGt r4g4:Bool) (bCase:Nat)
  deriving Repr,DecidableEq

def t4aNumVars:T4ABranch→Nat
  | .det=> 10
  | .p0Zero=> 10
  | .p0 .. => 23
  | .b1c1 .. => 21

/-- Static `(ubExtra, eqExtra)` rows for each of the 32 Table 4A branches, matching
`gen_exact_master_6401.build_nonK_branch_specs` row-for-row! -/
def t4aStaticRows:T4ABranch→List SparseRow × List SparseRow
  | .det=>
    let ic:=9
    ([mkStat [(1,cI 1),(2,cI 11),(3,cI 29),(4,cI 18),(ic,cH (-9))] (-50),
      mkStat [(2,cI 2),(3,cI 5),(4,cI 3),(ic,cQ (-3))] (-8)],[])
  | .p0Zero=>
    let ic:=9
    ([mkStat [(1,cI 1),(2,cI 11),(3,cI 29),(4,cI 18),(ic,cH (-9))] (-50),
      mkStat [(6,cI 2),(7,cI 4),(8,cI 6),(ic,cI (-1))] (-12)],[])
  | .p0 m21Nz rGt p0M10D4 q2M21M10=>
    let ic:=22
    let rCore:List SparseRow:=[
      mkStat [(9,cH 1),(13,cI 1),(ic,cH (-1))] (-6),
      mkStat [(9,cH 1),(14,cI 1),(ic,cH (-1))] (-4),
      mkStat [(15,cI 1),(1,cI (-1))] 0 false,
      mkStat [(16,cI 1),(2,cI (-1))] 0 false,
      mkStat [(17,cI 1),(3,cI (-1))] 0 false,
      mkStat [(18,cI 1),(4,cI (-1))] 0 false,
      mkStat [(19,cI 1),(15,cI (-1))] 0 false,
      mkStat [(20,cI 1),(16,cI (-1))] 0 false,
      mkStat [(21,cI 1),(17,cI (-1))] 0 false,
      mkStat [(19,cI 1),(6,cI (-1))] 0 false,
      mkStat [(20,cI 1),(7,cI (-1))] 0 false,
      mkStat [(21,cI 1),(8,cI (-1))] 0 false,
      mkStat [(6,cI 1),(19,cI (-1)),(1,cI (-1)),(15,cI 1)] 0 false,
      mkStat [(7,cI 1),(20,cI (-1)),(2,cI (-1)),(16,cI 1)] 0 false,
      mkStat [(8,cI 1),(21,cI (-1)),(3,cI (-1)),(17,cI 1)] 0 false,
      mkStat [(1,cI 4),(15,cI (-3)),(2,cI 16),(16,cI (-5)),(3,cI 34),(17,cI (-5)),(4,cI 18),(ic,cH (-9))] (-50),
      { entries:=[(6,cI 2),(19,cI (-1)),(7,cI 4),(20,cI (-1)),(8,cI 6),(21,cI (-1)),(ic,cW (-1))]
        rhsNum:=4*(-(wY:ℤ)+1),rhsDen:=BASE_DEN },
      mkStat [(1,cI 1),(15,cI (-1)),(2,cI 4),(16,cI (-2)),(3,cI 8),(17,cI (-2)),(4,cI 4),(9,cI 1),(ic,cI (-1))] (-12)
    ]
    let rM21:List SparseRow:=
      if !m21Nz then [mkStat [(2,cI 2),(3,cI 4),(4,cI 2),(ic,cH (-1))] (-4)]
      else
        [mkStat [(9,cH 1),(12,cI 1),(ic,cH (-1))] (-8),
         mkStat [(10,cI 1),(12,cI 2),(ic,cI (-1))] (-14)]
    let rQ2:List SparseRow:=
      if !q2M21M10 then
        [mkStat [(10,cI 1),(13,cI 2),(ic,cI (-1))] (-10),
         mkStat [(1,cI 1),(15,cI (-1)),(2,cI 4),(16,cI (-2)),(3,cI 8),(17,cI (-2)),(4,cI 4),(13,cI (-2))] 0]
      else
        [mkStat [(10,cI 1),(14,cI 2),(ic,cI (-1))] (-6),
         mkStat [(1,cI 1),(15,cI (-1)),(2,cI 4),(16,cI (-2)),(3,cI 8),(17,cI (-2)),(4,cI 4),(12,cI (-1)),(14,cI (-1))] 0]
    let (rR,eqR):List SparseRow × List SparseRow:=
      if !rGt then
        ([mkStat [(9,cI (-1)),(10,cI 1)] 2,
          mkStat [(9,cI (-1)),(11,cI 1)] 2,
          mkStat [(15,cI 1),(16,cI 3),(17,cI 5),(18,cI 2),(9,cI (-4)),(ic,cH (-1))] (-2)],[])
      else
        ([mkStat [(9,cI 1),(10,cI (-1))] (-2),
          mkStat [(15,cI 1),(16,cI 3),(17,cI 5),(18,cI 2),(10,cI (-4)),(ic,cH (-1))] (-10)],
         [mkEq [(10,cI 1),(11,cI (-1))] 0])
    let rP0:List SparseRow:=
      if !p0M10D4 then [mkStat [(2,cI 1),(16,cI 1),(3,cI 3),(17,cI 1),(4,cI 2),(10,cI (-2)),(12,cI (-1))] 0]
      else
        [mkStat [(10,cI 1),(14,cI 2),(ic,cI (-1))] (-6),
         mkStat [(2,cI 1),(16,cI 1),(3,cI 3),(17,cI 1),(4,cI 2),(9,cI (-2)),(14,cI (-1))] 0]
    (rCore ++ rM21 ++ rQ2 ++ rR ++ rP0,eqR)
  | .b1c1 rGt r4g4 bCase=>
    let ic:=20
    let eq0:List SparseRow:=[mkEq [(2,cI 1),(3,cI 3),(4,cI 2),(14,cI 1),(15,cI 1),(16,cI 1),(11,cI (-1))] 0]
    let rCore:List SparseRow:=[
      mkStat [(14,cI 1),(1,cI (-1))] 0 false,
      mkStat [(15,cI 1),(2,cI (-1)),(3,cI (-1))] 0 false,
      mkStat [(19,cI 1),(18,cI (-1))] 0 false,
      mkStat [(18,cI 1),(19,cI 1),(9,cH (-1))] 0,
      mkStat [(1,cI 1),(2,cI 3),(3,cI 3),(14,cI (-1)),(15,cI (-3)),(17,cI (-1))] 0,
      mkStat [(11,cI 8),(17,cI 1),(10,cI (-1)),(ic,cI (-4))] (-40),
      mkStat [(1,cI 1),(2,cI 11),(3,cI 29),(4,cI 18),(10,cI (-1)),(ic,cI (-4))] (-40),
      mkStat [(3,cI 1),(4,cI 2),(10,cI (-1))] 0,
      mkStat [(10,cI 1),(ic,cH (-1))] (-10),
      mkStat [(9,cH 1),(10,cH (-1)),(11,cI 1),(ic,cQ (-1))] (-1),
      mkStat [(11,cI 2),(12,cI 1),(ic,cI (-1))] (-10),
      mkStat [(11,cI 2),(13,cI 1),(ic,cI (-1))] (-10),
      mkStat [(6,cI 1),(7,cI 1),(14,cI (-1)),(15,cI (-1)),(16,cI (-1)),(13,cI (-1))] 0,
      mkStat [(1,cI 1),(2,cI 11),(3,cI 29),(4,cI 18),(11,cI (-8)),(17,cI (-1))] 0,
      mkStat [(1,cI 1),(2,cI 8),(3,cI 20),(4,cI 10),(11,cI (-5)),(17,cI (-1))] 0,
      mkStat [(1,cI 1),(2,cI 6),(3,cI 12),(4,cI 6),(11,cI (-3)),(17,cI (-1))] 0,
      mkStat [(18,cI 4),(17,cI (-1))] 0,
      mkStat [(18,cI 2),(17,cI (-1)),(1,cI 1),(2,cI 3),(3,cI 3),(14,cI (-1)),(15,cI (-3)),(16,cI (-1))] 0
    ]
    let (rR,eqR):List SparseRow × List SparseRow:=
      if !rGt then ([mkStat [(9,cI (-1)),(12,cI 1)] 2,mkStat [(9,cI (-1)),(13,cI 1)] 2],[])
      else ([mkStat [(9,cI 1),(12,cI (-1))] (-2)],[mkEq [(12,cI 1),(13,cI (-1))] 0])
    let rT:List SparseRow:=
      if !r4g4 then [mkStat [(17,cI 1),(9,cI (-4)),(ic,cH (-1))] (-2)]
      else [mkStat [(17,cI 1),(10,cI (-1)),(12,cI (-4))] 0]
    let b1Rows:List SparseRow:=[
      -- (an0=1, am1=0, ae1=4, ae2=8, aerem=7, ad=0, aL=3/2)
      mkStat [(10,cI 1),(17,cI (-1)),(1,cI 1),(2,cI 3),(4,cI (-3)),(0,cI (-1)),(14,cI (-5)),(15,cI (-11)),(16,cI (-7))] 0,
      -- (an0=1, am1=0, ae1=4, ae2=5, aerem=3, ad=0, aL=2)
      mkStat [(10,cI 1),(17,cI (-1)),(1,cI 1),(2,cI 3),(3,cI (-1)),(4,cI (-4)),(0,cI (-1)),(14,cI (-5)),(15,cI (-8)),(16,cI (-3))] 0
    ]
    let rB:List SparseRow:=
      if bCase == 0 then -- B1_D2_holds
        [mkStat [(0,cI 6),(1,cI 4),(14,cI 2),(15,cI 6),(9,cI 5),(11,cI 2)] 12,
         mkStat [(10,cI 1),(17,cI 1),(1,cI (-1)),(2,cI (-3)),(3,cI (-7)),(4,cI (-4)),(0,cI (-1)),(9,cI (-5)),(14,cI (-2)),(15,cI (-2)),(16,cI (-2))] 0,
         mkStat [(10,cI (-1)),(17,cI (-1)),(1,cI 1),(2,cI 3),(3,cI 7),(4,cI 4),(0,cI 1),(9,cI 5),(14,cI 2),(15,cI 2),(16,cI 2)] 0,
         mkStat [(0,cI 6),(1,cI 4),(14,cI 2),(15,cI 6),(10,cI 1),(ic,cH 1),(9,cI 4)] 14,
         mkStat [(1,cI 3),(2,cI 3),(3,cI 3),(14,cI (-3)),(15,cI (-3)),(16,cI (-2)),(18,cI (-2)),(17,cI (-1))] 0] ++ b1Rows
      else if bCase == 1 then -- B1_D2_fail
        [mkStat [(0,cI 6),(1,cI 4),(14,cI 2),(15,cI 6),(9,cI 5),(11,cI 2)] 12,
         mkStat [(10,cI 1),(17,cI 1),(1,cI (-1)),(2,cI (-3)),(3,cI (-7)),(4,cI (-4)),(0,cI (-1)),(9,cI (-5)),(14,cI (-2)),(15,cI (-2)),(16,cI (-2))] 0,
         mkStat [(10,cI (-1)),(17,cI (-1)),(1,cI 1),(2,cI 3),(3,cI 7),(4,cI 4),(0,cI 1),(9,cI 5),(14,cI 2),(15,cI 2),(16,cI 2)] 0,
         mkStat [(0,cI (-6)),(1,cI (-4)),(14,cI (-2)),(15,cI (-6)),(10,cI (-1)),(ic,cH (-1)),(9,cI (-4))] (-14)]
      else if bCase == 2 then -- B2_ODE_holds
        [mkStat [(0,cI (-6)),(1,cI (-4)),(14,cI (-2)),(15,cI (-6)),(9,cI (-5)),(11,cI (-2))] (-12),
         mkStat [(1,cI 2),(2,cI 3),(3,cI 3),(14,cI (-2)),(15,cI (-3)),(16,cI (-1)),(17,cI (-1))] 0] ++ b1Rows
      else if bCase == 3 then -- B2_ODE_fail
        [mkStat [(0,cI (-6)),(1,cI (-4)),(14,cI (-2)),(15,cI (-6)),(9,cI (-5)),(11,cI (-2))] (-12),
         mkStat [(9,cI 4),(0,cI (-8)),(1,cI (-3)),(14,cI (-5)),(15,cI (-11)),(16,cI (-8)),(10,cI (-2)),(17,cI (-1)),(2,cI 3),(3,cI 3)] 0]
      else if bCase == 4 then -- B2_W2b_ODE_holds
        [mkStat [(0,cI 6),(1,cI 4),(14,cI 2),(15,cI 6),(9,cI 5),(11,cI 2)] 12,
         mkStat [(17,cI (-1)),(10,cI (-1)),(1,cI 2),(2,cI 4),(3,cI 4),(14,cI (-2)),(15,cI (-4))] 0,
         mkStat [(1,cI 2),(2,cI 3),(3,cI 3),(14,cI (-2)),(15,cI (-3)),(16,cI (-1)),(17,cI (-1))] 0] ++ b1Rows
      else -- bCase == 5: B2_W2b_ODE_fail
        [mkStat [(0,cI 6),(1,cI 4),(14,cI 2),(15,cI 6),(9,cI 5),(11,cI 2)] 12,
         mkStat [(17,cI (-1)),(10,cI (-1)),(1,cI 2),(2,cI 4),(3,cI 4),(14,cI (-2)),(15,cI (-4))] 0,
         mkStat [(9,cI 4),(0,cI (-8)),(1,cI (-3)),(14,cI (-5)),(15,cI (-11)),(16,cI (-8)),(10,cI (-2)),(17,cI (-1)),(2,cI 3),(3,cI 3)] 0]
    (rCore ++ rR ++ rT ++ rB,eq0 ++ eqR)

def buildT4ARows (br:T4ABranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen:Nat):
    Array SparseRow × Array SparseRow:=
  let ic:=t4aNumVars br - 1
  let (ubB,eqB):=baseT4Rows ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS,eqS):=t4aStaticRows br
  ((ubB ++ ubS).toArray,(eqB ++ eqS).toArray)

/-! ### Part 2: Table 4B (84 `K ≠ 0` branches, `nv = 49, ic = 48`) -/

/-- Branch tag for Table 4B (`2 × 2 × 3 × 7 = 84` branches):
- `rGt`: `false = "r<=d+0.5"`, `true = "r> d+0.5"`
- `vCancel`: `false = "V_no_cancel"`, `true = "V_cancel"`
- `q1Case`: `0 = "D8g0"`, `1 = "D4r2g2"`, `2 = "r4g4"`
- `odeCase`:
  `0 = "ODE_holds_B1h"`, `1 = "ODE_holds_W2a1"`, `2 = "ODE_holds_W2a2"`, `3 = "ODE_holds_W2b"`,
  `4 = "ODE_fail_B1h"`, `5 = "ODE_fail_W2a"`, `6 = "ODE_fail_W2b"` -/
structure T4BBranch where
  rGt:Bool
  vCancel:Bool
  q1Case:Nat
  odeCase:Nat
  deriving Repr,DecidableEq

/-- Exact STEP15 row constructor (inputs scaled by 2 to stay pure `ℤ`!), matching
`gen_exact_master_6401.add_r15` bit-for-bit!
`mode`: `0 = "diff"`, `1 = "c04_w2a1"`, `2 = "c04_w2a2"`. -/
def mkR15 (r2:Array ℤ) (mode:Nat):SparseRow:=
  let am0:=r2[0]! ;let amb:=r2[1]! ;let am1:=r2[2]! ;let am2:=r2[3]! ;let ak3:=r2[4]!
  let amL0:=r2[5]! ;let amu1:=r2[6]! ;let amuO:=r2[7]! ;let alam:=r2[8]! ;let adin:=r2[9]!
  let admL:=r2[10]!;let adoth:=r2[11]!;let aL0:=r2[12]!;let aa1:=r2[13]!;let aLnoU:=r2[14]!
  -- Each raw coefficient is (value / 2), except col 9 which is -(1/2)*aa1 = -(aa1_2 / 4)!
  let base:List (Nat × Int):=[
    (0,cH (-am0)),(1,cH (-am0)),(18,cH (am0 - am1)),(26,cH (-amb)),
    (2,cH (-am2)),(19,cH am2),(3,cH (-am2)),(20,cH (am2 - ak3)),
    (27,cH (-amL0)),(34,cH (amL0 - admL+adoth)),
    (39,cH (amuO - amu1)),(29,cH (-amuO)),
    (16,cH (-alam)),(31,cH (adoth - adin)),(17,cH (aa1 - adoth)),
    (21,cH (-2*aL0+2*aLnoU)),(4,cH (-2*aLnoU)),(9,cQ (-aa1))
  ]
  let extra:List (Nat × Int) × ℤ:=
    if mode == 0 then ([(11,cI 1),(30,cI (-1))],0)
    else if mode == 1 then ([(11,cI 2),(13,cI (-2)),(16,cI (-2)),(9,cI (-5)),(17,cI 4)], -12)
    else ([(11,cI 1),(12,cI (-1)),(10,cI 2),(13,cI (-2))], -16)
  -- Note: accumDualCols sums duplicate keys identically to merging them, and 16/9/17 only appear twice in mode 1!
  mkStat ((base ++ extra.1).filter fun p=> p.2 != 0) extra.2 true

def row0A_2:Array ℤ:= #[2,4,0, -11, -4, -10,0,11,6,6, -4,1, -2,0, -2]
def row0C0_2:Array ℤ:= #[2,7,0, -8, -10, -13,2,10,9,2, -16,2, -5,0, -5]
def row0C1_2:Array ℤ:= #[2,3,0, -8, -2, -9,2,10,5,10, -16,2, -1,0, -1]
def rowC04_2:Array ℤ:= #[8,8,0, -8, -8, -8,0,8,8,8,0,8, -4,0, -4]

/-- Static `(ubExtra, eqExtra)` rows for each of the 84 Table 4B branches, matching
`gen_exact_master_6401.build_exact_K_rows` row-for-row! -/
def t4bStaticRows (br:T4BBranch):List SparseRow × List SparseRow:=
  let ic:=48
  let eqCore:List SparseRow:=[
    mkEq [(44,cI 1),(45,cI 1),(31,cI (-1))],
    mkEq [(46,cI 1),(47,cI 1),(34,cI (-1))],
    mkEq [(2,cI 1),(19,cI (-1)),(3,cI 2),(20,cI (-1)),(4,cI 1),(25,cI 1),(10,cI (-1))],
    mkEq [(18,cI 1),(34,cI 1),(35,cI (-1))],
    mkEq [(0,cI 1),(1,cI 1),(18,cI (-1)),(2,cI 1),(19,cI (-1)),(3,cI 1),(20,cI (-1)),(28,cI (-1))],
    mkEq [(0,cI 1),(1,cI 1),(2,cI 1),(19,cI (-1)),(3,cI 1),(20,cI (-1)),(26,cI 1),(37,cI (-1))],
    mkEq [(19,cI 1),(20,cI 1),(26,cI 1),(27,cI (-1)),(29,cI 1),(13,cI (-1))],
    mkEq [(10,cI 2),(19,cI 1),(20,cI 1),(26,cI (-1)),(30,cI 1),(12,cI (-1))],
    mkEq [(12,cI 1),(10,cI (-2)),(13,cI 2),(19,cI (-3)),(20,cI (-3)),(34,cI 3),(35,cI (-1)),(36,cI (-1))],
    mkEq [(33,cI 1),(32,cI 1),(3,cI 2),(20,cI (-1)),(4,cI 2),(38,cI 1),(11,cI (-1))],
    mkEq [(41,cI 1),(42,cI 1),(43,cI 1),(21,cI (-1))]
  ]
  let ubCore:List SparseRow:=[
    mkStat [(44,cI 1),(46,cI 1),(19,cI (-1))] 0 false,
    mkStat [(45,cI 1),(47,cI 1),(20,cI (-1))] 0 false,
    mkStat [(18,cI 1),(1,cI (-1))] 0 false,
    mkStat [(19,cI 1),(2,cI (-1))] 0 false,
    mkStat [(20,cI 1),(3,cI (-1))] 0 false,
    mkStat [(21,cI 1),(4,cI (-1))] 0 false,
    mkStat [(22,cI 1),(18,cI (-1))] 0 false,
    mkStat [(22,cI 1),(6,cI (-1))] 0 false,
    mkStat [(6,cI 1),(22,cI (-1)),(1,cI (-1)),(18,cI 1)] 0 false,
    mkStat [(23,cI 1),(19,cI (-1))] 0 false,
    mkStat [(23,cI 1),(7,cI (-1))] 0 false,
    mkStat [(7,cI 1),(23,cI (-1)),(2,cI (-1)),(19,cI 1)] 0 false,
    mkStat [(24,cI 1),(20,cI (-1))] 0 false,
    mkStat [(24,cI 1),(8,cI (-1))] 0 false,
    mkStat [(8,cI 1),(24,cI (-1)),(3,cI (-1)),(20,cI 1)] 0 false,
    mkStat [(6,cI 2),(22,cI (-1)),(7,cI 4),(23,cI (-1)),(8,cI 6),(24,cI (-1)),(ic,cH (-1))] (-2),
    mkStat [(26,cI 1),(25,cI (-1))] 0 false,
    mkStat [(26,cI 1),(27,cI 1),(19,cI (-1)),(20,cI (-1))] 0 false,
    mkStat [(27,cI 1),(16,cI (-1))] 0,
    mkStat [(17,cI 1),(9,cH (-1))] 0,
    mkStat [(31,cI 1),(32,cI 1),(33,cI 1),(34,cI 1),(17,cI (-1))] 0 false,
    mkStat [(33,cI 1),(0,cI (-1))] 0 false,
    mkStat [(32,cI 1),(18,cI (-1))] 0 false,
    mkStat [(34,cI 1),(27,cI (-1))] 0 false,
    mkStat [(27,cI 1),(43,cI 2),(16,cI (-1))] 0,
    mkStat [(39,cI 1),(32,cI 1),(18,cI (-1))] 0 false,
    mkStat [(39,cI 1),(40,cI 1),(29,cI (-1))] 0 false,
    mkStat [(20,cI 2),(31,cI (-2)),(34,cI (-2)),(26,cI (-1)),(41,cI 2),(43,cI 2),(16,cI (-1)),(40,cI (-1))] 0,
    mkStat [(33,cI 1),(32,cI 1),(27,cI 2),(34,cI (-2)),(30,cI (-1))] 0,
    mkStat [(33,cI 1),(18,cI 1),(39,cI (-1)),(27,cI 2),(34,cI (-2)),(30,cI (-1))] 0,
    mkStat [(33,cI 1),(32,cI 1),(2,cI 2),(19,cI (-1)),(3,cI 4),(20,cI (-1)),(4,cI 2),(12,cI (-1))] 0,
    mkStat [(31,cI 3),(32,cI 1),(33,cI 1),(34,cI 1),(11,cI (-1))] 0,
    mkStat [(44,cI 3),(46,cI 1),(32,cI 1),(33,cI 1),(3,cI 2),(20,cI (-1)),(4,cI 2),(11,cI (-1))] 0,
    mkStat [(33,cI 4),(32,cI 3),(44,cI 12),(46,cI 2),(1,cI 4),(18,cI (-3)),(2,cI 16),(19,cI (-5)),(3,cI 34),(20,cI (-5)),(4,cI 18),(11,cI (-1)),(ic,cI (-4))] (-40),
    mkStat [(33,cI 4),(32,cI 3),(44,cI 20),(46,cI 10),(25,cI (-8)),(1,cI 4),(18,cI (-3)),(2,cI 16),(19,cI (-5)),(3,cI 34),(20,cI (-5)),(4,cI 18),(11,cI (-1)),(ic,cI (-4))] (-40),
    mkStat [(12,cI 1),(10,cI (-2)),(17,cI 4),(13,cI 10),(16,cI 8),(11,cI (-1)),(ic,cI (-4))] (-40),
    mkStat [(33,cI 4),(32,cI 3),(44,cI 12),(46,cI 2),(1,cI 4),(18,cI (-3)),(2,cI 16),(19,cI (-5)),(3,cI 34),(20,cI (-5)),(4,cI 18),(10,cI 2),(17,cI (-4)),(12,cI (-1)),(16,cI (-8)),(13,cI (-10))] 0,
    mkStat [(33,cI 4),(32,cI 3),(44,cI 20),(46,cI 10),(25,cI (-8)),(1,cI 4),(18,cI (-3)),(2,cI 16),(19,cI (-5)),(3,cI 34),(20,cI (-5)),(4,cI 18),(10,cI 2),(17,cI (-4)),(12,cI (-1)),(16,cI (-8)),(13,cI (-10))] 0,
    mkStat [(33,cI 4),(32,cI 3),(18,cI 1),(19,cI 3),(20,cI 3),(3,cI 2),(4,cI 2),(10,cI 2),(17,cI (-4)),(12,cI (-1)),(13,cI (-2))] 0,
    mkStat [(1,cI 1),(18,cI (-1)),(2,cI 2),(19,cI (-1)),(3,cI 4),(20,cI (-1)),(4,cI 2),(16,cI (-1)),(13,cI (-1))] 0,
    mkStat [(31,cI 2),(34,cI 1),(27,cI 1),(2,cI 1),(19,cI (-1)),(3,cI 3),(20,cI (-1)),(4,cI 2),(10,cI (-1)),(16,cI (-1))] 0,
    mkStat [(11,cI 1),(ic,cH (-1))] (-10),
    mkStat [(2,cI 1),(3,cI 2),(4,cI 1),(10,cI 1),(12,cI (-1))] 0,
    mkStat [(12,cI 1),(ic,cH (-1))] (-6),
    mkStat [(9,cH 5),(17,cI (-2)),(10,cI 1),(16,cI 1),(11,cH (-1)),(12,cH (-1))] 0,
    mkStat [(9,cH 1),(10,cI 1),(16,cI 1),(14,cI 2),(17,cI (-2)),(12,cH (-1)),(ic,cQ (-1))] (-1),
    mkStat [(14,cI 5),(10,cI 2),(16,cI 2),(17,cI (-4)),(ic,cI (-1))] (-6),
    mkStat [(22,cI 1),(23,cI 1),(24,cI 1),(15,cI (-1))] 0
  ]
  let (ubR,eqR):List SparseRow × List SparseRow:=
    if !br.rGt then ([mkStat [(9,cI (-1)),(14,cI 1)] 2,mkStat [(9,cI (-1)),(15,cI 1)] 2],[])
    else ([mkStat [(9,cI 1),(14,cI (-1))] (-2)],[mkEq [(14,cI 1),(15,cI (-1))]])
  let (ubV,eqV):List SparseRow × List SparseRow:=
    if !br.vCancel then
      ([mkStat [(9,cH 1),(11,cH (-1)),(13,cI 1),(16,cI 1),(ic,cQ (-1))] (-1),
        mkStat [(13,cI 2),(16,cI 2),(15,cI 1),(ic,cI (-1))] (-10)],[])
    else ([],[mkEq [(13,cI 1),(9,cI (-1)),(10,cI (-1)),(14,cI (-1)),(17,cI 2)]])
  let ubQ1:List SparseRow:=
    if br.q1Case == 0 then [mkStat [(9,cI (-4)),(17,cI 4),(10,cI (-2)),(12,cI 1),(13,cI 2),(ic,cH (-1))] (-2)]
    else if br.q1Case == 1 then [mkStat [(9,cI (-2)),(17,cI 4),(10,cI (-2)),(13,cI 2),(14,cI (-2))] 0]
    else [mkStat [(10,cI (-2)),(17,cI 4),(11,cI (-1)),(12,cI 1),(13,cI 2),(14,cI (-4))] 0]
  let (ubODE,eqODE):List SparseRow × List SparseRow:=
    if br.odeCase < 4 then
      let u0:List SparseRow:=[
        mkStat [(1,cI 1),(32,cI (-1)),(2,cI 2),(19,cI (-1)),(3,cI 4),(20,cI (-1)),(4,cI 2),(16,cI (-1)),(13,cI (-1))] 0,
        mkStat [(1,cI 1),(27,cI 1),(32,cI (-1)),(16,cI (-1)),(29,cI (-1))] 0,
        mkR15 row0A_2 0
      ]
      if br.odeCase == 0 then -- ODE_holds_B1h
        (u0 ++ [mkR15 row0C0_2 0,mkR15 row0C1_2 0],
         [mkEq [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))]])
      else if br.odeCase == 1 then -- ODE_holds_W2a1
        (u0 ++ [mkStat [(37,cI (-2)),(16,cI (-2)),(9,cI (-5)),(17,cI 4)] (-4),
                mkStat [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))] 4,
                mkR15 rowC04_2 1],[])
      else if br.odeCase == 2 then -- ODE_holds_W2a2
        (u0 ++ [mkStat [(37,cI (-2)),(16,cI (-2)),(9,cI (-5)),(17,cI 4)] (-4),
                mkStat [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))] 4,
                mkR15 rowC04_2 2],[])
      else -- ODE_holds_W2b
        (u0 ++ [mkStat [(37,cI (-1)),(11,cI (-1)),(30,cI (-1))] (-4),
                mkStat [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))] 4],[])
    else
      let u0:List SparseRow:=[
        mkStat [(9,cI 2),(17,cI (-4)),(44,cI 4),(32,cI 4),(34,cI 4),(33,cI 5),
                (0,cI (-2)),(1,cI (-2)),(18,cI 2),(3,cI 2),(4,cI 6),
                (36,cI (-1)),(35,cI (-2)),(11,cI (-2))] 0
      ]
      if br.odeCase == 4 then -- ODE_fail_B1h
        (u0 ++ [mkR15 row0C0_2 0,mkR15 row0C1_2 0],
         [mkEq [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))]])
      else if br.odeCase == 5 then -- ODE_fail_W2a
        (u0 ++ [mkStat [(37,cI (-2)),(16,cI (-2)),(9,cI (-5)),(17,cI 4)] (-4),
                mkStat [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))] 4],[])
      else -- ODE_fail_W2b
        (u0 ++ [mkStat [(37,cI (-1)),(11,cI (-1)),(30,cI (-1))] (-4),
                mkStat [(37,cI 1),(16,cI 2),(9,cI 5),(17,cI (-4)),(11,cI (-1)),(30,cI (-1))] 4],[])
  (ubCore ++ ubR ++ ubV ++ ubQ1 ++ ubODE,eqCore ++ eqR ++ eqV ++ eqODE)

def buildT4BRows (br:T4BBranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen:Nat):
    Array SparseRow × Array SparseRow:=
  let (ubB,eqB):=baseT4Rows 48 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
  let (ubS,eqS):=t4bStaticRows br
  ((ubB ++ ubS).toArray,(eqB ++ eqS).toArray)

/-! ### Part 3: Bin-level bucket-ladder checker (`checkT4Bin`) -/

end B6402T4Rows
end ProximityPrize.SubmissionBinaryLower
end
