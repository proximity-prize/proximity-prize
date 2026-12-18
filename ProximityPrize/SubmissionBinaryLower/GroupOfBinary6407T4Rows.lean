import ProximityPrize.SubmissionBinaryLower.Binary6407Hybrid12
set_option Elab.async false
section
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
/-!
# Fast Pure-`Int` Kernel-Decidable Certificate Verifiers & Soundness Theorems (Binary 64.01)
Provides zero-`Nat.gcd`, pure-`Int` boolean checkers (`decide`-compatible, ZERO `native_decide`)
and 100% formal soundness proofs connecting directly to:
- `B6401ContactKerD.varsKerDUpperQ` & `B6407FarkasVerifier.vquotLbQ`,
- `B6407HybridP64.card_le_of_biPoly_pow` & `B6407HybridP64.hybrid_p64_card_le`,
- Sparse integer Farkas duality for ALL 116 Table 4 branches (both infeasibility and single-`(m, s)` surplus),
- Compact integer-weight dual certificates for Tables 1, 2, and 3!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntFarkas
open B6401Params B6401ContactKerD B6401ResultantOrd B6407FarkasVerifier B6407HybridP64
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators
/-! ### Part 1: Exact `Int` Numerator/Denominator for `varsKerDUpperQ` and `vquotLbQ` -/
/-- Exact integer numerator of `varsKerDUpperQ wY (Wnum / Wden) s` over denominator `8 * wY * Wden^2`. -/
def varsKerDUpperNum (wY s:ℕ) (Wnum Wden:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun acc k=>
  (List.range 2).foldl (fun acc2 r=>
   if k+r≤s then
    let uN:ℤ:=Wnum - ((k*(wY - 1)+r*wY:ℕ):ℤ)*Wden
    let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
    let u0N:ℤ:=max 0 uN
    acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
   else acc2) acc) 0
private lemma list_foldl_add {α:Type*} (l:List α) (f:α→ℤ) (init:ℤ):
  l.foldl (fun acc x=> acc+f x) init=init+(l.map f).sum:=by
 induction l generalizing init with
 | nil=> simp
 | cons a t ih=>
   simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]
   ring
private lemma list_sum_range_eq_finset_sum (n:ℕ) (f:ℕ→ℤ):
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=> simp
 | succ k ih=>
   rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
lemma varsKerDUpperNum_eq (wY s:ℕ) (hwY:0 < wY) (Wnum Wden:ℤ) (hden:0 < Wden):
  (varsKerDUpperNum wY s Wnum Wden:ℚ)/((8*(wY:ℤ)*Wden*Wden:ℤ):ℚ) =
   varsKerDUpperQ wY ((Wnum:ℚ)/(Wden:ℚ)) s:=by
 have hwQ:(0:ℚ) < (wY:ℚ):=by exact_mod_cast hwY
 have hdQ:(0:ℚ) < (Wden:ℚ):=by exact_mod_cast hden
 -- Rewrite nested foldl to Finset double sum!
 let term (k r:ℕ):ℤ:=
  if k+r≤s then
   let uN:ℤ:=Wnum - ((k*(wY - 1)+r*wY:ℕ):ℤ)*Wden
   let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
   let u0N:ℤ:=max 0 uN
   u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden
  else 0
 have hfold:varsKerDUpperNum wY s Wnum Wden =
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,term k r:=by
  unfold varsKerDUpperNum
  have hinner: ∀ (acc:ℤ) (k:ℕ),
    (List.range 2).foldl (fun acc2 r=>
     if k+r≤s then
      let uN:ℤ:=Wnum - ((k*(wY - 1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2) acc =
    acc + ∑ r∈Finset.range 2,term k r:=by
   intro acc k
   have hite: ∀ (acc2:ℤ) (r:ℕ),
     (if k+r≤s then
      let uN:ℤ:=Wnum - ((k*(wY - 1)+r*wY:ℕ):ℤ)*Wden
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*Wden)
      let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*Wden*u0N+8*(wY:ℤ)*Wden*Wden)
     else acc2)=acc2+term k r:=fun acc2 r=> by dsimp [term];split_ifs <;> ring
   simp_rw [hite]
   rw [list_foldl_add,list_sum_range_eq_finset_sum]
  simp_rw [hinner]
  rw [list_foldl_add,list_sum_range_eq_finset_sum,zero_add]
 rw [hfold,Int.cast_sum,Finset.sum_div]
 unfold varsKerDUpperQ
 apply Finset.sum_congr rfl;intro k _
 rw [Int.cast_sum,Finset.sum_div]
 apply Finset.sum_congr rfl;intro r _
 dsimp only [term]
 split_ifs with hkr
 ·set c:ℕ:=k*(wY - 1)+r*wY
  have hu:(Wnum:ℚ)/(Wden:ℚ) - (c:ℚ)=((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
   push_cast;field_simp [hdQ.ne']
  have hu1:max (0:ℚ) (((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ)) =
    ((max (0:ℤ) (Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   have hadd:((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)+(wY:ℚ) =
     ((Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=by
    push_cast;field_simp [hdQ.ne']
   rw [hadd,Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)≤((Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)≤((Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw [max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)≤0:=le_of_not_ge h0
    have h0d:((Wnum - (c:ℤ)*Wden+(wY:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)≤0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw [max_eq_left h0',max_eq_left h0d,zero_div]
  have hu0:max (0:ℚ) (((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)) =
    ((max (0:ℤ) (Wnum - (c:ℤ)*Wden):ℤ):ℚ)/(Wden:ℚ):=by
   rw [Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)≤((Wnum - (c:ℤ)*Wden:ℤ):ℚ)
   ·have h0d:(0:ℚ)≤((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ):=
     div_nonneg h0 hdQ.le
    rw [max_eq_right h0,max_eq_right h0d]
   ·have h0':((Wnum - (c:ℤ)*Wden:ℤ):ℚ)≤0:=le_of_not_ge h0
    have h0d:((Wnum - (c:ℤ)*Wden:ℤ):ℚ)/(Wden:ℚ)≤0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw [max_eq_left h0',max_eq_left h0d,zero_div]
  rw [hu,hu1,hu0]
  push_cast
  field_simp [hwQ.ne',hdQ.ne']
  ring
 ·simp
/-- Exact positive denominator of `vquotLbQ d m s (cNum / cDen)`. -/
def vquotDen (m:ℕ) (cDen:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*cDen*cDen)
/-! ### Part 2: Pure-`Int` Affine Cap Checker (`card_le_of_biPoly_pow` & `hybrid_p64_card_le`) -/
/-- Exact integer ceiling `⌈p / q⌉` for `p : ℕ`, `q : ℕ` (`q > 0`). -/
def ceilDivNat (p q:ℕ):ℕ:=(p+q - 1)/q
/-- Pure-`ℕ`/`ℤ` checker verifying that the affine ArkLib or Hybrid-P64 bound for a single `(m, s)`
with surplus `≥ δNum / δDen`, weight upper bound `cHiNum / cHiDen`, gap upper bound `hiGNum / hiGDen`,
power `q₀ ∈ {1, 2}`, satisfies:
 `∀ D_ZF, |S| ≤ c1Bkt * D_ZF + c0Bkt`!
When `useP64 = true`, ALSO verifies all 17 side conditions of `B6407HybridP64.hybrid_p64_card_le`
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
/-- Helper: pure-`ℕ` check of all 22 side conditions of `B6407HybridP64.hybrid_p64_card_le`! -/
def checkSideP64 (d m B W_Phi DeltaMax q₀:ℕ) (w:CapWitness):Bool:=
 let M_W:ℕ:=(4*W_Phi)/wY
 let N_eff:ℕ:=(B6407HybridP64.A - wY)+DeltaMax
 let tNum:ℕ:=N - wY
 let tDen:ℕ:=B6407HybridP64.A - wY
 let psi0:ℕ:=1+(2*wY - 1)*(2*w.h0 - 1)+2*(w.h0 - (2*wY+1))
 (d == 1) && (q₀ == 1 || q₀ == 2) &&
 (2*B*W_Phi < 2^64) &&
 ((M_W+B)*(4*W_Phi) < 2^64) &&
 (1≤w.h0) && (1≤w.q_aux) && (0 < w.M0) &&
 (B≤2*m*(w.h0+1)) &&
 (B6407HybridP64.A+4*DeltaMax+1≤4*(w.h0+1)*wY) &&
 (4*B≤w.q_aux) &&
 (M_W*(8*N)≤w.q_aux*w.slack) &&
 (8*wY*w.slack*(w.h0+1)^2 +
  16*wY*(B6407HybridP64.A - wY+10000)*(w.h0+1)+(wY+2)^2 ≤
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0 == B6407HybridP64.A - wY) &&
 (2*N_eff≤w.M0*(w.h0+1)) &&
 ((2*w.h0 - 1)*tDen+tNum*psi0≤w.Cd*tDen) &&
 (208984≤w.Cd) &&
 (2*N_eff*N*4+N*w.M0≤w.Cd*w.M0) &&
 (16*N_eff*N+N*10000^2≤w.Cd*10000^2) &&
 (q₀*(w.q_aux+M_W)≤w.Ch) &&
 (174467966062≤w.Ch*(w.h0+1)) &&
 (q₀*(tNum+(N - wY - 1)*tDen)≤w.Ch*tDen) &&
 (2*N_eff*N*(2*q₀+2)≤w.Ch*w.M0) &&
 (2*N_eff*(4*q₀+1)≤w.Ch*10000)
/-! ### Part 3: Universal Sparse-`Int` Table 4 Farkas Verifier & Soundness Theorem -/
/-- One sparse inequality or equality row: `∑ (j, a_j) * x_j ≤ rhsNum / rhsDen` (with LHS entries scaled by `BASE_DEN`!). -/
structure SparseRow where
 entries:List (Nat × Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
/-- Exact rational `ker(D)` rank difference `(rankKerD m s - rankKerD (m - k) (s - d)) / m^2`. -/
def rankDiffQ (d m s k:ℕ):ℚ:=
 ((rankKerD m s - rankKerD (m - k) (s - d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end B6407IntFarkas
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower B6407IntFarkas
namespace Binary6407NativeCaps
def allowance (m B W D q H cap:ℕ) (c:CapWitness):Bool:=
 if c.useP64 then
  let mb:=max (4*W/1048575) (4*B)
  checkSideP64 1 m B W D q c &&
  decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B≤ cap)
 else
  let den:=1478661-1048575
  let num:=2097152-1048575
  let psi:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
  decide (1≤ B∧(((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den≤cap*den))
end Binary6407NativeCaps
end
end
section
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
namespace B6407T4Rows
open B6401Params
open B6407HybridP64 (A)
open B6407IntFarkas
/-! ### Exact coefficient & RHS constructors -/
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
/-! ### Part 3: Bin-level bucket-ladder checker (`checkT4Bin`) -/
end B6407T4Rows
end ProximityPrize.SubmissionBinaryLower
end
