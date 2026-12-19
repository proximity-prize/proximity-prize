import ProximityPrize.SubmissionLower.CascadePair7014
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.20 cover separately
budgets static content and the remaining moving degrees. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Stage-1 Reverse Cofactor Assignment & 3-Tier Terminal Evaluator (`ReverseCheck7014.lean`)

Provides the pure-`Int` computable Stage-1 reverse cofactor assignment bound (`thm:reverse`)
with zero-knapsack 3-tier terminal excess (`Tier A`, `Tier B1`, `Tier B2`) over all 10 one-pole
rows of a `WindowCert`, together with its exact combinatorial soundness proof `reverse_check_sound`.
-/

namespace Koala7014.ReverseCheck

open Koala7000.IsolatedJet22J (p7000)
open Koala7014.IsolatedJet22J (T7014 b7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 addClass4 leCap4 leClass4
  J4 M4 I4 UClass4 Y0Class4 J0Class4 ray4 cap4OfRow chamber4_cap4OfRow)
open Koala7000.StaticDiff (T7000 b7000 Cstat csConst cpConst)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7014.CascadePair (eAxis coord5 pairGuardsBool pairRatesNat pairMatInt)
open scoped BigOperators

/-! ### 1. Row-to-Cap4 Conversions, 10-Row Remaining Caps, and Prefix-Max Rates -/

/-- Chamber 4-cap + `deg_z` class of a `BankRow`. -/
def rowClass4 (r : BankRow) : Class4 :=
  (cap4OfRow r.D r.w r.t r.u, r.A)

/-- Remaining 5-cap `u_s` after stage `s ∈ Fin 10` (`u_0 = rowClass4 (ones 0)`,
`u_{s+1} = min(u_s, floor(rowClass4 (ones (s+1)) / (g_{s+1} + 1)))`). -/
def curAux (ones : Fin 10 → BankRow) : ℕ → Class4
  | 0 => rowClass4 (ones 0)
  | j + 1 =>
    let prev := curAux ones j
    if hj : j + 1 < 10 then
      let r := ones ⟨j + 1, hj⟩
      let c := cap4OfRow r.D r.w r.t r.u
      let d := r.g + 1
      ((min prev.1.1 (c.1 / d),
        min prev.1.2.1 (c.2.1 / d),
        min prev.1.2.2.1 (c.2.2.1 / d),
        min prev.1.2.2.2 (c.2.2.2 / d)),
       min prev.2 (r.A / d))
    else prev

def curOfOnes (ones : Fin 10 → BankRow) (j : Fin 10) : Class4 :=
  curAux ones j.1

lemma curOfOnes_zero (ones : Fin 10 → BankRow) :
    curOfOnes ones 0 = rowClass4 (ones 0) := rfl

lemma curOfOnes_succ (ones : Fin 10 → BankRow) (j : ℕ) (hj : j + 1 < 10) :
    curOfOnes ones ⟨j + 1, hj⟩ =
      let prev := curOfOnes ones ⟨j, by omega⟩
      let r := ones ⟨j + 1, hj⟩
      let c := cap4OfRow r.D r.w r.t r.u
      let d := r.g + 1
      ((min prev.1.1 (c.1 / d),
        min prev.1.2.1 (c.2.1 / d),
        min prev.1.2.2.1 (c.2.2.1 / d),
        min prev.1.2.2.2 (c.2.2.2 / d)),
       min prev.2 (r.A / d)) := by
  simp only [curOfOnes, curAux, dite_eq_left hj]

/-- Raw axis rate vector `b_s : Fin 5 → ℕ` for stage `s ∈ Fin 10`:
- `s = 0`: static positive-`E` surface rate `csConst k * M4(e_i, p_0, p_0)` (0 on axis 4).
- `1 ≤ s ≤ 9`: `pairRatesNat k (curOfOnes ones (s - 1)) (rowClass4 (ones s)) ...`. -/
def rawRate (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) : Fin 5 → ℕ :=
  if hs : s.1 = 0 then
    let p0 := cap4OfRow (ones 0).D (ones 0).w (ones 0).t (ones 0).u
    fun i => csConst k * (M4 (eAxis i).1 p0 p0).toNat
  else
    pairRatesNat k (curOfOnes ones ⟨s.1 - 1, by omega⟩) (rowClass4 (ones s)) C0 B0 g0 C1 B1 g1

/-- Prefix-max rate `c_s = max_{0 ≤ r ≤ s} b_r` for `s ∈ Fin 10`. -/
def prefixMaxAux (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) : ℕ → Fin 5 → ℕ
  | 0 => rawRate k ones C0 B0 g0 C1 B1 g1 0
  | j + 1 =>
    let prev := prefixMaxAux k ones C0 B0 g0 C1 B1 g1 j
    if hj : j + 1 < 10 then
      fun i => max (prev i) (rawRate k ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i)
    else prev

def prefixMax (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) : Fin 5 → ℕ :=
  prefixMaxAux k ones C0 B0 g0 C1 B1 g1 s.1

lemma prefixMax_zero (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) :
    prefixMax k ones C0 B0 g0 C1 B1 g1 0 = rawRate k ones C0 B0 g0 C1 B1 g1 0 := rfl

lemma prefixMax_succ (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (j : ℕ) (hj : j + 1 < 10) (i : Fin 5) :
    prefixMax k ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i =
      max (prefixMax k ones C0 B0 g0 C1 B1 g1 ⟨j, by omega⟩ i)
          (rawRate k ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i) := by
  simp only [prefixMax, prefixMaxAux, dite_eq_left hj]

lemma rawRate_le_prefixMax (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) (i : Fin 5) :
    rawRate k ones C0 B0 g0 C1 B1 g1 s i ≤ prefixMax k ones C0 B0 g0 C1 B1 g1 s i := by
  rcases s with ⟨s, hs⟩
  cases s with
  | zero => exact le_rfl
  | succ j => rw [prefixMax_succ k ones C0 B0 g0 C1 B1 g1 j hs i]; exact le_max_right _ _

lemma prefixMax_mono (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (j : ℕ) (hj : j + 1 < 10) (i : Fin 5) :
    prefixMax k ones C0 B0 g0 C1 B1 g1 ⟨j, by omega⟩ i ≤
      prefixMax k ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i := by
  rw [prefixMax_succ k ones C0 B0 g0 C1 B1 g1 j hj i]; exact le_max_left _ _

/-- Fixed stripping + primary lower/z-only/moving-value cost `C_fix`. -/
def fixedCostNat (k : ℕ) (ones : Fin 10 → BankRow) (C0 C1 : Cap4) : ℕ :=
  let p0 := cap4OfRow (ones 0).D (ones 0).w (ones 0).t (ones 0).u
  let a0 := (ones 0).A
  csConst k * ((J4 C0).toNat + (J4 C1).toNat) +
    cpConst k * (p0.1 * p0.1 + C0.1 * C0.1 + C1.1 * C1.1) + 2 * a0 + p7000 * p0.1

/-- Standard provisional Abel base `B = C_fix + c_1 · u_0 + ∑_{s=2}^9 (c_s - c_{s-1}) · u_{s-1}`. -/
def provBaseNat (k : ℕ) (ones : Fin 10 → BankRow) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) : ℕ :=
  let cur := curOfOnes ones
  let c := prefixMax k ones C0 B0 g0 C1 B1 g1
  fixedCostNat k ones C0 C1 +
    (∑ i : Fin 5, c ⟨1, by decide⟩ i * coord5 (cur 0) i) +
    ∑ j : Fin 8, ∑ i : Fin 5,
      (c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i) * coord5 (cur ⟨j.1 + 1, by omega⟩) i

/-! ### 2. Stage-1 Cofactor Chamber Cap `qHat` and Three-Tier Terminal Excess -/

/-- Chamber cofactor cap `qHat(q1, X_*)` for `P` and `P_z` after stripping `D^2` of cap `2 * X_*`. -/
def qHat (q1 Xstar : Cap4) : Cap4 :=
  let d' := q1.1 - 2 * Xstar.1
  let t' := q1.2.1 - 2 * Xstar.2.1
  let u' := q1.2.2.1 - 2 * Xstar.2.2.1
  let w' := q1.2.2.2 - 2 * Xstar.2.2.2
  let th := min (min d' t') w'
  let uh := min u' (min th (w' / 2))
  let wh := min w' (th + uh)
  (d', th, uh, wh)

lemma chamber4_qHat (q1 Xstar : Cap4) : Chamber4 (qHat q1 Xstar) := by
  unfold Chamber4 qHat
  dsimp only
  omega

lemma leCap4_qHat {q1 Xstar cP : Cap4} (hP : Chamber4 cP)
    (hd : cP.1 + 2 * Xstar.1 ≤ q1.1)
    (ht : cP.2.1 + 2 * Xstar.2.1 ≤ q1.2.1)
    (hu : cP.2.2.1 + 2 * Xstar.2.2.1 ≤ q1.2.2.1)
    (hw : cP.2.2.2 + 2 * Xstar.2.2.2 ≤ q1.2.2.2) :
    leCap4 cP (qHat q1 Xstar) := by
  unfold Chamber4 at hP
  unfold leCap4 qHat
  dsimp only at hP ⊢
  omega

lemma leCap4_qHat_le (q1 Xstar : Cap4) : leCap4 (qHat q1 Xstar) q1 := by
  unfold leCap4 qHat
  dsimp only
  omega

/-- Tier parameters `(tA, tB1, tB2, mB1, mB2, excHi)` matching `Anchor25QCertTypes.tierBankLo/Hi`.
Each tier bank `(D, w, u, A)` yields partner cap `((D + m_d, w + m_w, u + m_u, w + m_w), A + m_a)`
matching `TriWeightedAmbient (D + d) (w + r) (w + r) (u + h) (A + a - 1)`. -/
def isHiWindow (W : WindowCert) : Bool := decide (2601 ≤ W.lo)

def isHiHiWindow (W : WindowCert) : Bool := decide (3461 ≤ W.lo)

def tierABank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiHiWindow W then (285, 95, 44, 2000000)
  else if isHiWindow W then (274, 91, 42, 2000000) else (210, 71, 31, 4000000)

def tierB1Bank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiHiWindow W then (390, 116, 53, 5000000)
  else if isHiWindow W then (390, 116, 53, 2000000) else (360, 108, 48, 5400000)

def tierB2Bank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiHiWindow W then (370, 126, 57, 4000000)
  else if isHiWindow W then (349, 122, 54, 4000000) else (265, 92, 39, 4000000)

def tierB1Max (W : WindowCert) : Class4 :=
  if isHiWindow W then ((4, 2, 1, 2), 398) else ((5, 2, 1, 2), 398)

def tierB2Max : Class4 := ((7, 2, 1, 2), 398)

def tierHiExc (W : WindowCert) : ℕ :=
  if isHiWindow W then 2 * (398 + 5 * p7000) else 0

/-- Partner `Class4` of `G = M * θ_z` when `M` lies in bank `(D, w, u, A)` and `θ` has cap `m`. -/
def tierPartnerCap (bk : ℕ × ℕ × ℕ × ℕ) (m : Class4) : Class4 :=
  ((bk.1 + m.1.1, bk.2.1 + m.1.2.2.2, bk.2.2.1 + m.1.2.2.1, bk.2.1 + m.1.2.2.2), bk.2.2.2 + m.2)

lemma chamber4_tierPartnerCap {bk : ℕ × ℕ × ℕ × ℕ} {m : Class4}
    (hbk1 : 2 * bk.2.2.1 ≤ bk.2.1) (hbk2 : bk.2.1 + m.1.2.2.2 ≤ bk.1 + m.1.1) (hm : Chamber4 m.1) :
    Chamber4 (tierPartnerCap bk m).1 := by
  unfold Chamber4 at hm ⊢
  unfold tierPartnerCap
  dsimp only at hm ⊢
  omega

/-- Excess vector `exA : Fin 5 → ℕ` for Tier A above `c_9`, and scalar per-prime excess `EB : ℕ`
for Tier B1 / Tier B2 (including `tierHiExc W` on HI windows). -/
def termParams (W : WindowCert) : (Fin 5 → ℕ) × ℕ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let u9 := curOfOnes W.ones ⟨9, by decide⟩
  let c9 := prefixMax k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨9, by decide⟩
  let rA := pairRatesNat k u9 (tierPartnerCap (tierABank W) u9) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let rB1 := pairRatesNat k (tierB1Max W) (tierPartnerCap (tierB1Bank W) (tierB1Max W)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let rB2 := pairRatesNat k tierB2Max (tierPartnerCap (tierB2Bank W) tierB2Max) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let exA : Fin 5 → ℕ := fun i => rA i - c9 i
  let mB1 := tierB1Max W
  let mB2 := tierB2Max
  let EB1 := (∑ i : Fin 5, (rB1 i - c9 i) * coord5 mB1 i) + tierHiExc W
  let EB2 := (∑ i : Fin 5, (rB2 i - c9 i) * coord5 mB2 i) + tierHiExc W
  (exA, max EB1 EB2)

/-- Zero-knapsack 3-tier terminal excess over `uB ∈ 0..min(u9.u, u)` at remaining cap `min(u9, X_*)`. -/
def termExcessAux (r0m r1m r2m r3m u9a : ℕ) (e0 e1 e2 e3 e4 EB : ℕ) : ℕ → ℕ
  | 0 => e0 * r0m + e1 * r1m + e2 * r2m + e3 * r3m + e4 * u9a
  | n + 1 =>
    let cur := (n + 1) * EB + e0 * (r0m - (n + 1)) + e1 * (r1m - (n + 1)) +
      e2 * (r2m - (n + 1)) + e3 * (r3m - 2 * (n + 1)) + e4 * (u9a - (n + 1))
    max (termExcessAux r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB n) cur

lemma le_termExcessAux {r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB : ℕ} :
    ∀ {k uB : ℕ}, uB ≤ k →
      uB * EB + e0 * (r0m - uB) + e1 * (r1m - uB) + e2 * (r2m - uB) +
        e3 * (r3m - 2 * uB) + e4 * (u9a - uB) ≤
      termExcessAux r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB k
  | 0, uB, h => by
    have hu : uB = 0 := Nat.eq_zero_of_le_zero h
    subst hu; simp [termExcessAux]
  | k + 1, uB, h => by
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · exact (le_termExcessAux (Nat.le_of_lt_succ hlt)).trans (le_max_left _ _)
    · exact le_max_right _ _

def termExcessNat (W : WindowCert) (Xstar : Cap4) : ℕ :=
  let u9 := curOfOnes W.ones ⟨9, by decide⟩
  let (exA, EB) := termParams W
  -- If B uses all remaining u-degree then A is empty.
  let u := min u9.1.2.2.1 Xstar.2.2.1
  max (u * EB) (termExcessAux (min u9.1.1 Xstar.1) (min u9.1.2.1 Xstar.2.1)
    (min u9.1.2.2.1 Xstar.2.2.1) (min u9.1.2.2.2 Xstar.2.2.2) u9.2
    (exA 0) (exA 1) (exA 2) (exA 3) (exA 4) EB (u - 1))

/-- Stage-2..9 penalty `p_i(x) = ∑_{s=2}^9 (c_s[i] - c_{s-1}[i]) * (u_{s-1}[i] - x)`. -/
def penCoord (W : WindowCert) (i : Fin 4) (x : ℕ) : ℕ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let c := prefixMax k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  ∑ j : Fin 8,
    (c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc) *
      (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc - x)

/-- A surviving divisor of u-degree at least c contributes at least
(c,c,c,2c) in the chamber. -/
def cutLevel (W : WindowCert) : ℕ := if isHiWindow W then 3 else 1

def cutPoint (W : WindowCert) : Cap4 :=
  (cutLevel W, cutLevel W, cutLevel W, 2 * cutLevel W)

def comparison (W : WindowCert) (q : Cap4) : Cap4 :=
  if W.tight then qHat q (cutPoint W) else q

def priceAt (W : WindowCert) (x : Cap4) : WindowCert :=
  { W with tight := decide (cutLevel W ≤ x.2.2.1) }

/-- Exact Stage-1 reverse-assignment objective `reverseExpr W Xstar : ℤ` from Theorem `thm:reverse`. -/
def reverseExpr (W : WindowCert) (Xstar : Cap4) : ℤ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let u0 := cur 0
  let q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  let A1 := (W.ones 1).A
  let y : Class4 := (qHat q1 Xstar, A1)
  let b0 := rawRate k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  let c1 := prefixMax k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨1, by decide⟩
  let mat := pairMatInt k u0 (comparison W q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let ai (i : Fin 5) : ℤ :=
    max (b0 i : ℤ) (∑ j : Fin 5, mat i j * (coord5 y j : ℤ))
  (provBaseNat k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g : ℤ) +
    (termExcessNat W Xstar : ℤ) -
    (penCoord W 0 Xstar.1 : ℤ) - (penCoord W 1 Xstar.2.1 : ℤ) -
    (penCoord W 2 Xstar.2.2.1 : ℤ) - (penCoord W 3 Xstar.2.2.2 : ℤ) +
    (ai 0 - (c1 0 : ℤ)) * ((u0.1.1 - Xstar.1 : ℕ) : ℤ) +
    (ai 1 - (c1 1 : ℤ)) * ((u0.1.2.1 - Xstar.2.1 : ℕ) : ℤ) +
    (ai 2 - (c1 2 : ℤ)) * ((u0.1.2.2.1 - Xstar.2.2.1 : ℕ) : ℤ) +
    (ai 3 - (c1 3 : ℤ)) * ((u0.1.2.2.2 - Xstar.2.2.2 : ℕ) : ℤ) +
    max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) * (u0.2 : ℤ)

/-! ### 3. Fast Precomputed Kernel Checker (`reverseCheckRange`) & Exact Soundness -/

/-- Flat 8-stage penalty table `(dc_s, u_{s-1})` for `s = 2..9` on one jet axis. -/
structure Pen8 where
  dc2 : ℕ
  u2 : ℕ
  dc3 : ℕ
  u3 : ℕ
  dc4 : ℕ
  u4 : ℕ
  dc5 : ℕ
  u5 : ℕ
  dc6 : ℕ
  u6 : ℕ
  dc7 : ℕ
  u7 : ℕ
  dc8 : ℕ
  u8 : ℕ
  dc9 : ℕ
  u9 : ℕ
  deriving DecidableEq

/-- Flattened precomputed parameters for fast pure-`Int` kernel evaluation over `(a, t, u, w)`. -/
structure FastRevData where
  B : ℤ
  u0d : ℕ
  u0t : ℕ
  u0u : ℕ
  u0w : ℕ
  u0a : ℕ
  u1d : ℕ
  u1t : ℕ
  u1u : ℕ
  u1w : ℕ
  u9d : ℕ
  u9t : ℕ
  u9u : ℕ
  u9w : ℕ
  u9a : ℕ
  q1d : ℕ
  q1t : ℕ
  q1u : ℕ
  q1w : ℕ
  A1 : ℕ
  b00 : ℤ
  b01 : ℤ
  b02 : ℤ
  b03 : ℤ
  b04 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ
  c13 : ℤ
  c14 : ℤ
  m00 : ℤ
  m01 : ℤ
  m02 : ℤ
  m03 : ℤ
  m04 : ℤ
  m10 : ℤ
  m11 : ℤ
  m12 : ℤ
  m13 : ℤ
  m14 : ℤ
  m20 : ℤ
  m21 : ℤ
  m22 : ℤ
  m23 : ℤ
  m24 : ℤ
  m30 : ℤ
  m31 : ℤ
  m32 : ℤ
  m33 : ℤ
  m34 : ℤ
  m40 : ℤ
  m41 : ℤ
  m42 : ℤ
  m43 : ℤ
  m44 : ℤ
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  EB : ℕ
  p0 : Pen8
  p1 : Pen8
  p2 : Pen8
  p3 : Pen8
  deriving DecidableEq

def mkFastRevData (W : WindowCert) : FastRevData :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let u0 := cur 0
  let u1 := cur ⟨1, by decide⟩
  let u9 := cur ⟨9, by decide⟩
  let q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  let A1 := (W.ones 1).A
  let b0 := rawRate k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  let c := prefixMax k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let c1 := c ⟨1, by decide⟩
  let m := pairMatInt k u0 (comparison W q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let (exA, EB) := termParams W
  let mkP (i : Fin 4) : Pen8 :=
    { dc2 := c ⟨2, by decide⟩ i.castSucc - c ⟨1, by decide⟩ i.castSucc, u2 := coord5 (cur ⟨1, by decide⟩) i.castSucc
      dc3 := c ⟨3, by decide⟩ i.castSucc - c ⟨2, by decide⟩ i.castSucc, u3 := coord5 (cur ⟨2, by decide⟩) i.castSucc
      dc4 := c ⟨4, by decide⟩ i.castSucc - c ⟨3, by decide⟩ i.castSucc, u4 := coord5 (cur ⟨3, by decide⟩) i.castSucc
      dc5 := c ⟨5, by decide⟩ i.castSucc - c ⟨4, by decide⟩ i.castSucc, u5 := coord5 (cur ⟨4, by decide⟩) i.castSucc
      dc6 := c ⟨6, by decide⟩ i.castSucc - c ⟨5, by decide⟩ i.castSucc, u6 := coord5 (cur ⟨5, by decide⟩) i.castSucc
      dc7 := c ⟨7, by decide⟩ i.castSucc - c ⟨6, by decide⟩ i.castSucc, u7 := coord5 (cur ⟨6, by decide⟩) i.castSucc
      dc8 := c ⟨8, by decide⟩ i.castSucc - c ⟨7, by decide⟩ i.castSucc, u8 := coord5 (cur ⟨7, by decide⟩) i.castSucc
      dc9 := c ⟨9, by decide⟩ i.castSucc - c ⟨8, by decide⟩ i.castSucc, u9 := coord5 (cur ⟨8, by decide⟩) i.castSucc }
  { B := (provBaseNat k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g : ℤ)
    u0d := u0.1.1, u0t := u0.1.2.1, u0u := u0.1.2.2.1, u0w := u0.1.2.2.2, u0a := u0.2
    u1d := u1.1.1, u1t := u1.1.2.1, u1u := u1.1.2.2.1, u1w := u1.1.2.2.2
    u9d := u9.1.1, u9t := u9.1.2.1, u9u := u9.1.2.2.1, u9w := u9.1.2.2.2, u9a := u9.2
    q1d := q1.1, q1t := q1.2.1, q1u := q1.2.2.1, q1w := q1.2.2.2, A1 := A1
    b00 := b0 0, b01 := b0 1, b02 := b0 2, b03 := b0 3, b04 := b0 4
    c10 := c1 0, c11 := c1 1, c12 := c1 2, c13 := c1 3, c14 := c1 4
    m00 := m 0 0, m01 := m 0 1, m02 := m 0 2, m03 := m 0 3, m04 := m 0 4
    m10 := m 1 0, m11 := m 1 1, m12 := m 1 2, m13 := m 1 3, m14 := m 1 4
    m20 := m 2 0, m21 := m 2 1, m22 := m 2 2, m23 := m 2 3, m24 := m 2 4
    m30 := m 3 0, m31 := m 3 1, m32 := m 3 2, m33 := m 3 3, m34 := m 3 4
    m40 := m 4 0, m41 := m 4 1, m42 := m 4 2, m43 := m 4 3, m44 := m 4 4
    e0 := exA 0, e1 := exA 1, e2 := exA 2, e3 := exA 3, e4 := exA 4, EB := EB
    p0 := mkP 0, p1 := mkP 1, p2 := mkP 2, p3 := mkP 3 }

/-- Evaluate a flat 8-term penalty struct at `x` with zero overhead. -/
def evalPen8 (p : Pen8) (x : ℕ) : ℕ :=
  p.dc2 * (p.u2 - x) + p.dc3 * (p.u3 - x) + p.dc4 * (p.u4 - x) + p.dc5 * (p.u5 - x) +
  p.dc6 * (p.u6 - x) + p.dc7 * (p.u7 - x) + p.dc8 * (p.u8 - x) + p.dc9 * (p.u9 - x)

lemma evalPen8_mkFastRevData (W : WindowCert) (i : Fin 4) (x : ℕ) :
    evalPen8 (match i with
      | ⟨0, _⟩ => (mkFastRevData W).p0
      | ⟨1, _⟩ => (mkFastRevData W).p1
      | ⟨2, _⟩ => (mkFastRevData W).p2
      | ⟨3, _⟩ => (mkFastRevData W).p3) x = penCoord W i x := by
  fin_cases i <;>
    (unfold evalPen8 penCoord mkFastRevData; rw [Fin.sum_univ_eight]; rfl)

/-- Fast single-point evaluation of `reverseExpr W (a, t, u, w)` using hoisted `(a, t, u)` quantities. -/
def evalFastPt (D : FastRevData) (a t u w : ℕ)
    (baseATU : ℤ) (s0 s1 s2 s3 s4 : ℤ) (r0m r1m r2m : ℕ) : ℤ :=
  let j := D.q1w - 2 * w
  let d' := D.q1d - 2 * a
  let h := min d' (D.q1t - 2 * t)
  let th := min h j
  let uh := min (D.q1u - 2 * u) (min th (j / 2))
  let wh := min j (th + uh)
  let ai0 := max D.b00 (s0 + D.m01 * (th : ℤ) + D.m02 * (uh : ℤ) + D.m03 * (wh : ℤ))
  let ai1 := max D.b01 (s1 + D.m11 * (th : ℤ) + D.m12 * (uh : ℤ) + D.m13 * (wh : ℤ))
  let ai2 := max D.b02 (s2 + D.m21 * (th : ℤ) + D.m22 * (uh : ℤ) + D.m23 * (wh : ℤ))
  let ai3 := max D.b03 (s3 + D.m31 * (th : ℤ) + D.m32 * (uh : ℤ) + D.m33 * (wh : ℤ))
  let ai4 := max D.b04 (s4 + D.m41 * (th : ℤ) + D.m42 * (uh : ℤ) + D.m43 * (wh : ℤ))
  let term := max (r2m * D.EB) (termExcessAux r0m r1m r2m (min D.u9w w) D.u9a D.e0 D.e1 D.e2 D.e3 D.e4 D.EB (r2m - 1))
  baseATU + (term : ℤ) - (evalPen8 D.p3 w : ℤ) +
    (ai0 - D.c10) * ((D.u0d - a : ℕ) : ℤ) +
    (ai1 - D.c11) * ((D.u0t - t : ℕ) : ℤ) +
    (ai2 - D.c12) * ((D.u0u - u : ℕ) : ℤ) +
    (ai3 - D.c13) * ((D.u0w - w : ℕ) : ℤ) +
    max (0 : ℤ) (ai4 - D.c14) * (D.u0a : ℤ)

lemma evalFastPt_eq (W : WindowCert) (a t u w : ℕ) :
    let D := mkFastRevData W
    let d' := D.q1d - 2 * a
    let baseATU := D.B - (evalPen8 D.p0 a : ℤ) - (evalPen8 D.p1 t : ℤ) - (evalPen8 D.p2 u : ℤ)
    let s0 := D.m00 * (d' : ℤ) + D.m04 * (D.A1 : ℤ)
    let s1 := D.m10 * (d' : ℤ) + D.m14 * (D.A1 : ℤ)
    let s2 := D.m20 * (d' : ℤ) + D.m24 * (D.A1 : ℤ)
    let s3 := D.m30 * (d' : ℤ) + D.m34 * (D.A1 : ℤ)
    let s4 := D.m40 * (d' : ℤ) + D.m44 * (D.A1 : ℤ)
    evalFastPt D a t u w baseATU s0 s1 s2 s3 s4 (min D.u9d a) (min D.u9t t) (min D.u9u u) =
      reverseExpr W (a, t, u, w) := by
  dsimp only [evalFastPt, reverseExpr, termExcessNat]
  rw [show evalPen8 (mkFastRevData W).p0 a = penCoord W 0 a from evalPen8_mkFastRevData W 0 a,
    show evalPen8 (mkFastRevData W).p1 t = penCoord W 1 t from evalPen8_mkFastRevData W 1 t,
    show evalPen8 (mkFastRevData W).p2 u = penCoord W 2 u from evalPen8_mkFastRevData W 2 u,
    show evalPen8 (mkFastRevData W).p3 w = penCoord W 3 w from evalPen8_mkFastRevData W 3 w]
  dsimp only [mkFastRevData, qHat]
  simp only [Fin.sum_univ_five, coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hreorder : ∀ (x0 x1 x2 x3 x4 : ℤ),
      x0 + x4 + x1 + x2 + x3 = x0 + x1 + x2 + x3 + x4 := fun _ _ _ _ _ => by ring
  set k := b7000 + W.hi
  set C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  set C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  set cur := curOfOnes W.ones
  set u0 := cur 0
  set q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  set A1 := (W.ones 1).A
  set m := pairMatInt k u0 (comparison W q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  have hmi : ∀ (i : Fin 5) (d' th uh wh : ℕ),
      m i 0 * (d' : ℤ) + m i 4 * (A1 : ℤ) + m i 1 * (th : ℤ) + m i 2 * (uh : ℤ) + m i 3 * (wh : ℤ) =
      m i 0 * (d' : ℤ) + m i 1 * (th : ℤ) + m i 2 * (uh : ℤ) + m i 3 * (wh : ℤ) + m i 4 * (A1 : ℤ) :=
    fun _ _ _ _ _ => by ring
  rw [hmi 0, hmi 1, hmi 2, hmi 3, hmi 4]
  ring

/-- Innermost structural loop checking `w ∈ [wLo, wLo + steps]` (`steps = wHi - wLo`). -/
def checkW (D : FastRevData) (budget : ℤ) (a t u : ℕ)
    (baseATU s0 s1 s2 s3 s4 : ℤ) (r0m r1m r2m : ℕ) (wLo : ℕ) : ℕ → Bool
  | 0 => decide (evalFastPt D a t u wLo baseATU s0 s1 s2 s3 s4 r0m r1m r2m ≤ budget)
  | n + 1 =>
    decide (evalFastPt D a t u (wLo + n + 1) baseATU s0 s1 s2 s3 s4 r0m r1m r2m ≤ budget) &&
    checkW D budget a t u baseATU s0 s1 s2 s3 s4 r0m r1m r2m wLo n

lemma checkW_sound {D : FastRevData} {budget : ℤ} {a t u : ℕ}
    {baseATU s0 s1 s2 s3 s4 : ℤ} {r0m r1m r2m wLo : ℕ} :
    ∀ {n w : ℕ}, checkW D budget a t u baseATU s0 s1 s2 s3 s4 r0m r1m r2m wLo n = true →
      wLo ≤ w → w ≤ wLo + n →
      evalFastPt D a t u w baseATU s0 s1 s2 s3 s4 r0m r1m r2m ≤ budget
  | 0, w, hc, hlo, hhi => by
    have hw : w = wLo := by omega
    subst hw; simpa [checkW] using hc
  | n + 1, w, hc, hlo, hhi => by
    simp only [checkW, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.lt_or_eq_of_le hhi with hlt | rfl
    · exact checkW_sound hc.2 hlo (by omega)
    · simpa [Nat.add_assoc] using hc.1

/-- `u`-loop checking `u ∈ [0, uHi]`, and for each `u` checking `w ∈ [max (2*u) t, min (t+u) D.u1w]`. -/
def checkU (D : FastRevData) (budget : ℤ) (a t : ℕ)
    (baseAT s0 s1 s2 s3 s4 : ℤ) (r0m r1m : ℕ) : ℕ → Bool
  | 0 =>
    let wLo := t
    let wHi := min t D.u1w
    if wLo ≤ wHi then
      checkW D budget a t 0 (baseAT - (evalPen8 D.p2 0 : ℤ)) s0 s1 s2 s3 s4 r0m r1m 0 wLo (wHi - wLo)
    else true
  | u + 1 =>
    let wLo := max (2 * (u + 1)) t
    let wHi := min (t + (u + 1)) D.u1w
    let okCur :=
      if wLo ≤ wHi then
        checkW D budget a t (u + 1) (baseAT - (evalPen8 D.p2 (u + 1) : ℤ)) s0 s1 s2 s3 s4
          r0m r1m (min D.u9u (u + 1)) wLo (wHi - wLo)
      else true
    okCur && checkU D budget a t baseAT s0 s1 s2 s3 s4 r0m r1m u

lemma checkU_sound {D : FastRevData} {budget : ℤ} {a t : ℕ}
    {baseAT s0 s1 s2 s3 s4 : ℤ} {r0m r1m : ℕ} :
    ∀ {uHi u w : ℕ}, checkU D budget a t baseAT s0 s1 s2 s3 s4 r0m r1m uHi = true →
      u ≤ uHi → max (2 * u) t ≤ w → w ≤ min (t + u) D.u1w →
      evalFastPt D a t u w (baseAT - (evalPen8 D.p2 u : ℤ)) s0 s1 s2 s3 s4 r0m r1m (min D.u9u u) ≤ budget
  | 0, u, w, hc, hu, hwLo, hwHi => by
    have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
    subst hu0
    simp only [checkU, mul_zero, Nat.zero_max, add_zero, Nat.min_zero] at hc hwLo hwHi ⊢
    have hle : t ≤ min t D.u1w := le_trans hwLo hwHi
    rw [ite_eq_left hle] at hc
    exact checkW_sound hc hwLo (by omega)
  | uHi + 1, u, w, hc, hu, hwLo, hwHi => by
    simp only [checkU, Bool.and_eq_true] at hc
    rcases Nat.lt_or_eq_of_le hu with hlt | rfl
    · exact checkU_sound hc.2 (Nat.le_of_lt_succ hlt) hwLo hwHi
    · have hle : max (2 * (uHi + 1)) t ≤ min (t + (uHi + 1)) D.u1w := le_trans hwLo hwHi
      have hc1 := hc.1
      rw [ite_eq_left hle] at hc1
      exact checkW_sound hc1 hwLo (by omega)

/-- `t`-loop checking `t ∈ [0, tHi]`. -/
def checkT (D : FastRevData) (budget : ℤ) (a : ℕ)
    (baseA s0 s1 s2 s3 s4 : ℤ) (r0m : ℕ) : ℕ → Bool
  | 0 =>
    checkU D budget a 0 (baseA - (evalPen8 D.p1 0 : ℤ)) s0 s1 s2 s3 s4 r0m 0 0
  | t + 1 =>
    checkU D budget a (t + 1) (baseA - (evalPen8 D.p1 (t + 1) : ℤ)) s0 s1 s2 s3 s4
      r0m (min D.u9t (t + 1)) (min (t + 1) D.u1u) &&
    checkT D budget a baseA s0 s1 s2 s3 s4 r0m t

lemma checkT_sound {D : FastRevData} {budget : ℤ} {a : ℕ}
    {baseA s0 s1 s2 s3 s4 : ℤ} {r0m : ℕ} :
    ∀ {tHi t u w : ℕ}, checkT D budget a baseA s0 s1 s2 s3 s4 r0m tHi = true →
      t ≤ tHi → u ≤ min t D.u1u → max (2 * u) t ≤ w → w ≤ min (t + u) D.u1w →
      evalFastPt D a t u w (baseA - (evalPen8 D.p1 t : ℤ) - (evalPen8 D.p2 u : ℤ))
        s0 s1 s2 s3 s4 r0m (min D.u9t t) (min D.u9u u) ≤ budget
  | 0, t, u, w, hc, ht, hu, hwLo, hwHi => by
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simp only [checkT, Nat.zero_min, Nat.min_zero] at hc hu ⊢
    exact checkU_sound hc hu hwLo hwHi
  | tHi + 1, t, u, w, hc, ht, hu, hwLo, hwHi => by
    simp only [checkT, Bool.and_eq_true] at hc
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · exact checkT_sound hc.2 (Nat.le_of_lt_succ hlt) hu hwLo hwHi
    · exact checkU_sound hc.1 hu hwLo hwHi

/-- `a`-slice checker for `a ∈ [aLo, aLo + steps]`. -/
def checkARange (D : FastRevData) (budget : ℤ) (aLo : ℕ) : ℕ → Bool
  | 0 =>
    let a := aLo
    let d' := D.q1d - 2 * a
    let baseA := D.B - (evalPen8 D.p0 a : ℤ)
    let s0 := D.m00 * (d' : ℤ) + D.m04 * (D.A1 : ℤ)
    let s1 := D.m10 * (d' : ℤ) + D.m14 * (D.A1 : ℤ)
    let s2 := D.m20 * (d' : ℤ) + D.m24 * (D.A1 : ℤ)
    let s3 := D.m30 * (d' : ℤ) + D.m34 * (D.A1 : ℤ)
    let s4 := D.m40 * (d' : ℤ) + D.m44 * (D.A1 : ℤ)
    checkT D budget a baseA s0 s1 s2 s3 s4 (min D.u9d a) (min a D.u1t)
  | n + 1 =>
    let a := aLo + n + 1
    let d' := D.q1d - 2 * a
    let baseA := D.B - (evalPen8 D.p0 a : ℤ)
    let s0 := D.m00 * (d' : ℤ) + D.m04 * (D.A1 : ℤ)
    let s1 := D.m10 * (d' : ℤ) + D.m14 * (D.A1 : ℤ)
    let s2 := D.m20 * (d' : ℤ) + D.m24 * (D.A1 : ℤ)
    let s3 := D.m30 * (d' : ℤ) + D.m34 * (D.A1 : ℤ)
    let s4 := D.m40 * (d' : ℤ) + D.m44 * (D.A1 : ℤ)
    checkT D budget a baseA s0 s1 s2 s3 s4 (min D.u9d a) (min a D.u1t) &&
    checkARange D budget aLo n

lemma checkARange_sound {W : WindowCert} {budget : ℤ} {aLo : ℕ} :
    ∀ {n : ℕ} {Xstar : Cap4},
      checkARange (mkFastRevData W) budget aLo n = true →
      Chamber4 Xstar →
      aLo ≤ Xstar.1 → Xstar.1 ≤ aLo + n →
      leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1 →
      reverseExpr W Xstar ≤ budget
  | 0, ⟨a, t, u, w⟩, hc, hch, halo, hahi, hle => by
    have ha : a = aLo := by omega
    subst ha
    have ht : t ≤ min a (mkFastRevData W).u1t := le_min hch.2.1 hle.2.1
    have hu : u ≤ min t (mkFastRevData W).u1u := le_min hch.1 hle.2.2.1
    have hwLo : max (2 * u) t ≤ w := by unfold Chamber4 at hch; dsimp only at hch; omega
    have hwHi : w ≤ min (t + u) (mkFastRevData W).u1w := le_min hch.2.2.2 hle.2.2.2
    have hpt := checkT_sound hc ht hu hwLo hwHi
    rwa [evalFastPt_eq W a t u w] at hpt
  | n + 1, ⟨a, t, u, w⟩, hc, hch, halo, hahi, hle => by
    simp only [checkARange, Bool.and_eq_true] at hc
    rcases Nat.lt_or_eq_of_le hahi with hlt | rfl
    · exact checkARange_sound hc.2 hch halo (by omega) hle
    · have ht : t ≤ min (aLo + n + 1) (mkFastRevData W).u1t := le_min hch.2.1 hle.2.1
      have hu : u ≤ min t (mkFastRevData W).u1u := le_min hch.1 hle.2.2.1
      have hwLo : max (2 * u) t ≤ w := by unfold Chamber4 at hch; dsimp only at hch; omega
      have hwHi : w ≤ min (t + u) (mkFastRevData W).u1w := le_min hch.2.2.2 hle.2.2.2
      have hpt := checkT_sound hc.1 ht hu hwLo hwHi
      simpa [Nat.add_assoc, evalFastPt_eq] using hpt

/-- Full window reverse-assignment checker (`a ∈ [0, u1.1.1]`). -/
def checkAllReverseOK (W : WindowCert) (budget : ℤ) : Bool :=
  let D := mkFastRevData W
  checkARange D budget 0 D.u1d

private lemma mkFastRevData_u1d (W : WindowCert) :
    (mkFastRevData W).u1d = (curOfOnes W.ones ⟨1, by decide⟩).1.1 := rfl

theorem reverse_check_sound {W : WindowCert} {budget : ℤ}
    (hc : checkAllReverseOK W budget = true) {Xstar : Cap4}
    (hch : Chamber4 Xstar) (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExpr W Xstar ≤ budget :=
  checkARange_sound hc hch (Nat.zero_le _) (by rw [Nat.zero_add, mkFastRevData_u1d]; exact hle.1) hle

theorem reverse_check_of_chunks {W : WindowCert} {D : FastRevData} {budget : ℤ}
    (hD : mkFastRevData W = D)
    {a1 a2 a3 : ℕ}
    (h0 : checkARange D budget 0 a1 = true)
    (h1 : checkARange D budget (a1 + 1) a2 = true)
    (h2 : checkARange D budget (a1 + 1 + a2 + 1) a3 = true)
    (hcov : D.u1d ≤ a1 + 1 + a2 + 1 + a3)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExpr W Xstar ≤ budget := by
  have ha_le : Xstar.1 ≤ D.u1d := by
    rw [← hD, mkFastRevData_u1d]; exact hle.1
  by_cases c0 : Xstar.1 ≤ a1
  · exact checkARange_sound (hD ▸ h0) hch (Nat.zero_le _) (by omega) hle
  · by_cases c1 : Xstar.1 ≤ a1 + 1 + a2
    · exact checkARange_sound (hD ▸ h1) hch (by omega) c1 hle
    · exact checkARange_sound (hD ▸ h2) hch (by omega) (by omega) hle

theorem reverse_check_of_data {W : WindowCert} {D : FastRevData} {budget : ℤ}
    (hD : mkFastRevData W = D)
    (hc : checkARange D budget 0 D.u1d = true)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExpr W Xstar ≤ budget :=
  checkARange_sound (hD ▸ hc) hch (Nat.zero_le _) (by rw [Nat.zero_add, mkFastRevData_u1d]; exact hle.1) hle

/-! ### 3b. 4D Adaptive Box Checker (`boxUpper`, `checkBoxFuel`) & Exact Soundness -/

lemma qHat_antitone {q1 X1 X2 : Cap4} (h : leCap4 X1 X2) :
    leCap4 (qHat q1 X2) (qHat q1 X1) := by
  unfold leCap4 at h ⊢
  unfold qHat
  dsimp only at h ⊢
  have hwdiv : (q1.2.2.2 - 2 * X2.2.2.2) / 2 ≤ (q1.2.2.2 - 2 * X1.2.2.2) / 2 :=
    Nat.div_le_div_right (by omega)
  omega

lemma termExcessAux_mono {r0 r1 r2 r3 r0' r1' r2' r3' u9a e0 e1 e2 e3 e4 EB : ℕ}
    (h0 : r0 ≤ r0') (h1 : r1 ≤ r1') (h2 : r2 ≤ r2') (h3 : r3 ≤ r3') :
    ∀ {k k' : ℕ}, k ≤ k' →
      termExcessAux r0 r1 r2 r3 u9a e0 e1 e2 e3 e4 EB k ≤
      termExcessAux r0' r1' r2' r3' u9a e0 e1 e2 e3 e4 EB k'
  | k, 0, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    unfold termExcessAux
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ h1))
      (Nat.mul_le_mul_left _ h2)) (Nat.mul_le_mul_left _ h3)) le_rfl
  | k, k' + 1, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact (termExcessAux_mono h0 h1 h2 h3 (Nat.le_of_lt_succ hlt)).trans (le_max_left _ _)
    · unfold termExcessAux
      refine max_le_max (termExcessAux_mono h0 h1 h2 h3 le_rfl) ?_
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h0 _)))
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h1 _)))
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h2 _)))
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h3 _))) le_rfl

lemma termExcessNat_mono (W : WindowCert) {X1 X2 : Cap4} (h : leCap4 X1 X2) :
    termExcessNat W X1 ≤ termExcessNat W X2 := by
  unfold termExcessNat
  refine max_le_max (Nat.mul_le_mul_right _ (min_le_min le_rfl h.2.2.1)) ?_
  exact termExcessAux_mono
    (min_le_min le_rfl h.1) (min_le_min le_rfl h.2.1)
    (min_le_min le_rfl h.2.2.1) (min_le_min le_rfl h.2.2.2)
    (Nat.sub_le_sub_right (min_le_min le_rfl h.2.2.1) _)

lemma penCoord_antitone (W : WindowCert) (i : Fin 4) {x x' : ℕ} (h : x ≤ x') :
    penCoord W i x' ≤ penCoord W i x :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)

def nmin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b

lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have hlt : b < a := by
      by_contra hge
      have hle : a ≤ b := Nat.le_of_not_lt hge
      rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (min_eq_right hlt.le).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm

def imulBound (m : ℤ) (lo hi : ℕ) : ℤ :=
  match m with
  | Int.ofNat n => Int.ofNat (n * hi)
  | Int.negSucc n => Int.negOfNat ((n + 1) * lo)

lemma mul_le_imulBound (m : ℤ) {lo x hi : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    m * (x : ℤ) ≤ imulBound m lo hi := by
  cases m with
  | ofNat n =>
    dsimp only [imulBound]
    simp only [Int.ofNat_eq_natCast]
    exact_mod_cast Nat.mul_le_mul_left n hhi
  | negSucc n =>
    dsimp only [imulBound]
    rw [Int.negOfNat_eq, Int.ofNat_eq_natCast]
    have h1 : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
    rw [h1, neg_mul]
    have h2 : (((n + 1) * lo : ℕ) : ℤ) ≤ (((n + 1) * x : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (n + 1) hlo
    push_cast at h2 ⊢
    linarith

def iposMul (d : ℤ) (u : ℕ) : ℤ :=
  match d with
  | Int.ofNat n => Int.ofNat (n * u)
  | Int.negSucc _ => 0

lemma max_zero_mul_le_iposMul {a b : ℤ} (hab : a ≤ b) (u : ℕ) :
    max (0 : ℤ) a * (u : ℤ) ≤ iposMul b u := by
  cases b with
  | ofNat n =>
    dsimp only [iposMul]
    have hmax : max (0 : ℤ) a ≤ (n : ℤ) := max_le (Nat.cast_nonneg n) hab
    have hmul := mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg u)
    exact_mod_cast hmul
  | negSucc n =>
    dsimp only [iposMul]
    have ha0 : a ≤ 0 := hab.trans (by omega)
    rw [max_eq_left ha0, zero_mul]

/-- Fast kernel-native `qHat` evaluation via `Nat.ble`. -/
def qHatFast (q1d q1t q1u q1w a t u w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let d' := q1d - 2 * a
  let t' := q1t - 2 * t
  let u' := q1u - 2 * u
  let w' := q1w - 2 * w
  let th := nmin (nmin d' t') w'
  let uh := nmin u' (nmin th (w' / 2))
  let wh := nmin w' (th + uh)
  (d', th, uh, wh)

lemma qHatFast_eq (q1 : Cap4) (a t u w : ℕ) :
    qHatFast q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 a t u w = qHat q1 (a, t, u, w) := by
  unfold qHatFast qHat
  simp only [nmin_eq]

/-- Fast kernel-native `termExcessAux` using `Nat.ble`. -/
def termExcessFast (r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB : ℕ) : ℕ → ℕ
  | 0 => e0 * r0m + e1 * r1m + e2 * r2m + e3 * r3m + e4 * u9a
  | n + 1 =>
    let prev := termExcessFast r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB n
    let cur := (n + 1) * EB + e0 * (r0m - (n + 1)) + e1 * (r1m - (n + 1)) +
      e2 * (r2m - (n + 1)) + e3 * (r3m - 2 * (n + 1)) + e4 * (u9a - (n + 1))
    match Nat.ble prev cur with | true => cur | false => prev

lemma termExcessFast_eq (r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB : ℕ) :
    ∀ k : ℕ, termExcessFast r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB k =
      termExcessAux r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB k
  | 0 => rfl
  | n + 1 => by
    unfold termExcessFast termExcessAux
    rw [termExcessFast_eq r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB n]
    set prev := termExcessAux r0m r1m r2m r3m u9a e0 e1 e2 e3 e4 EB n
    set cur := (n + 1) * EB + e0 * (r0m - (n + 1)) + e1 * (r1m - (n + 1)) +
      e2 * (r2m - (n + 1)) + e3 * (r3m - 2 * (n + 1)) + e4 * (u9a - (n + 1))
    dsimp only
    cases h : Nat.ble prev cur
    · have hlt : cur < prev := by
        by_contra hge
        rw [Nat.ble_eq.mpr (Nat.le_of_not_lt hge)] at h; cases h
      exact (max_eq_left hlt.le).symm
    · exact (max_eq_right (Nat.ble_eq.mp h)).symm

/-- Sound upper bound on `reverseExpr W (a, t, u, w)` over the 4D box `[a0,a1] × [t0,t1] × [u0,u1] × [w0,w1]`. -/
def boxUpper (D : FastRevData) (a0 a1 t0 t1 u0 u1 w0 w1 : ℕ) : ℤ :=
  let (dHi, tHi, uHi, wHi) := qHatFast D.q1d D.q1t D.q1u D.q1w a0 t0 u0 w0
  let (dLo, tLo, uLo, wLo) := qHatFast D.q1d D.q1t D.q1u D.q1w a1 t1 u1 w1
  let ai0 := max D.b00 (imulBound D.m00 dLo dHi + imulBound D.m01 tLo tHi +
    imulBound D.m02 uLo uHi + imulBound D.m03 wLo wHi + D.m04 * (D.A1 : ℤ))
  let ai1 := max D.b01 (imulBound D.m10 dLo dHi + imulBound D.m11 tLo tHi +
    imulBound D.m12 uLo uHi + imulBound D.m13 wLo wHi + D.m14 * (D.A1 : ℤ))
  let ai2 := max D.b02 (imulBound D.m20 dLo dHi + imulBound D.m21 tLo tHi +
    imulBound D.m22 uLo uHi + imulBound D.m23 wLo wHi + D.m24 * (D.A1 : ℤ))
  let ai3 := max D.b03 (imulBound D.m30 dLo dHi + imulBound D.m31 tLo tHi +
    imulBound D.m32 uLo uHi + imulBound D.m33 wLo wHi + D.m34 * (D.A1 : ℤ))
  let ai4 := max D.b04 (imulBound D.m40 dLo dHi + imulBound D.m41 tLo tHi +
    imulBound D.m42 uLo uHi + imulBound D.m43 wLo wHi + D.m44 * (D.A1 : ℤ))
  let r0m := nmin D.u9d a1
  let r1m := nmin D.u9t t1
  let r2m := nmin D.u9u u1
  let r3m := nmin D.u9w w1
  let term := max (r2m * D.EB) (termExcessFast r0m r1m r2m r3m D.u9a D.e0 D.e1 D.e2 D.e3 D.e4 D.EB (r2m - 1))
  let pen := evalPen8 D.p0 a1 + evalPen8 D.p1 t1 + evalPen8 D.p2 u1 + evalPen8 D.p3 w1
  D.B + (term : ℤ) - (pen : ℤ) +
    imulBound (ai0 - D.c10) (D.u0d - a1) (D.u0d - a0) +
    imulBound (ai1 - D.c11) (D.u0t - t1) (D.u0t - t0) +
    imulBound (ai2 - D.c12) (D.u0u - u1) (D.u0u - u0) +
    imulBound (ai3 - D.c13) (D.u0w - w1) (D.u0w - w0) +
    iposMul (ai4 - D.c14) D.u0a

lemma reverseExpr_le_boxUpper (W : WindowCert) {a0 a1 t0 t1 u0 u1 w0 w1 a t u w : ℕ}
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (hw0 : w0 ≤ w) (hw1 : w ≤ w1) :
    reverseExpr W (a, t, u, w) ≤ boxUpper (mkFastRevData W) a0 a1 t0 t1 u0 u1 w0 w1 := by
  have hterm : termExcessNat W (a, t, u, w) ≤ termExcessNat W (a1, t1, u1, w1) :=
    termExcessNat_mono W ⟨ha1, ht1, hu1, hw1⟩
  have hp0 : penCoord W 0 a1 ≤ penCoord W 0 a := penCoord_antitone W 0 ha1
  have hp1 : penCoord W 1 t1 ≤ penCoord W 1 t := penCoord_antitone W 1 ht1
  have hp2 : penCoord W 2 u1 ≤ penCoord W 2 u := penCoord_antitone W 2 hu1
  have hp3 : penCoord W 3 w1 ≤ penCoord W 3 w := penCoord_antitone W 3 hw1
  unfold reverseExpr boxUpper
  rw [show evalPen8 (mkFastRevData W).p0 a1 = penCoord W 0 a1 from evalPen8_mkFastRevData W 0 a1,
    show evalPen8 (mkFastRevData W).p1 t1 = penCoord W 1 t1 from evalPen8_mkFastRevData W 1 t1,
    show evalPen8 (mkFastRevData W).p2 u1 = penCoord W 2 u1 from evalPen8_mkFastRevData W 2 u1,
    show evalPen8 (mkFastRevData W).p3 w1 = penCoord W 3 w1 from evalPen8_mkFastRevData W 3 w1]
  dsimp only [mkFastRevData]
  set q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  have hqLo : leCap4 (qHat q1 (a1, t1, u1, w1)) (qHat q1 (a, t, u, w)) :=
    qHat_antitone ⟨ha1, ht1, hu1, hw1⟩
  have hqHi : leCap4 (qHat q1 (a, t, u, w)) (qHat q1 (a0, t0, u0, w0)) :=
    qHat_antitone ⟨ha0, ht0, hu0, hw0⟩
  rw [qHatFast_eq q1 a0 t0 u0 w0, qHatFast_eq q1 a1 t1 u1 w1, termExcessFast_eq]
  simp only [nmin_eq, Fin.sum_univ_five, coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hrow : ∀ (m0 m1 m2 m3 m4 b0 : ℤ) (A1 : ℕ),
      max b0 (m0 * ((qHat q1 (a, t, u, w)).1 : ℤ) + m1 * ((qHat q1 (a, t, u, w)).2.1 : ℤ) +
        m2 * ((qHat q1 (a, t, u, w)).2.2.1 : ℤ) + m3 * ((qHat q1 (a, t, u, w)).2.2.2 : ℤ) + m4 * (A1 : ℤ)) ≤
      max b0 (imulBound m0 (qHat q1 (a1, t1, u1, w1)).1 (qHat q1 (a0, t0, u0, w0)).1 +
        imulBound m1 (qHat q1 (a1, t1, u1, w1)).2.1 (qHat q1 (a0, t0, u0, w0)).2.1 +
        imulBound m2 (qHat q1 (a1, t1, u1, w1)).2.2.1 (qHat q1 (a0, t0, u0, w0)).2.2.1 +
        imulBound m3 (qHat q1 (a1, t1, u1, w1)).2.2.2 (qHat q1 (a0, t0, u0, w0)).2.2.2 + m4 * (A1 : ℤ)) := by
    intro m0 m1 m2 m3 m4 b0 A1
    refine max_le_max le_rfl ?_
    have hm0 := mul_le_imulBound m0 hqLo.1 hqHi.1
    have hm1 := mul_le_imulBound m1 hqLo.2.1 hqHi.2.1
    have hm2 := mul_le_imulBound m2 hqLo.2.2.1 hqHi.2.2.1
    have hm3 := mul_le_imulBound m3 hqLo.2.2.2 hqHi.2.2.2
    linarith
  have hd_mul : ∀ {x y : ℤ} {u0v lo xv hi : ℕ}, x ≤ y → lo ≤ xv → xv ≤ hi →
      x * ((u0v - xv : ℕ) : ℤ) ≤ imulBound y (u0v - hi) (u0v - lo) := by
    intro x y u0v lo xv hi hxy hlo hhi
    exact (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)).trans
      (mul_le_imulBound _ (Nat.sub_le_sub_left hhi u0v) (Nat.sub_le_sub_left hlo u0v))
  set k := b7000 + W.hi
  set C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  set C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  set u0v := curOfOnes W.ones 0
  set A1 := (W.ones 1).A
  set b0 := rawRate k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  set c1 := prefixMax k W.ones C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨1, by decide⟩
  set mat := pairMatInt k u0v (comparison W q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  have h0 := hd_mul (sub_le_sub_right (hrow (mat 0 0) (mat 0 1) (mat 0 2) (mat 0 3) (mat 0 4) (b0 0) A1) (c1 0)) (u0v := u0v.1.1) ha0 ha1
  have h1 := hd_mul (sub_le_sub_right (hrow (mat 1 0) (mat 1 1) (mat 1 2) (mat 1 3) (mat 1 4) (b0 1) A1) (c1 1)) (u0v := u0v.1.2.1) ht0 ht1
  have h2 := hd_mul (sub_le_sub_right (hrow (mat 2 0) (mat 2 1) (mat 2 2) (mat 2 3) (mat 2 4) (b0 2) A1) (c1 2)) (u0v := u0v.1.2.2.1) hu0 hu1
  have h3 := hd_mul (sub_le_sub_right (hrow (mat 3 0) (mat 3 1) (mat 3 2) (mat 3 3) (mat 3 4) (b0 3) A1) (c1 3)) (u0v := u0v.1.2.2.2) hw0 hw1
  have h4 := max_zero_mul_le_iposMul (sub_le_sub_right (hrow (mat 4 0) (mat 4 1) (mat 4 2) (mat 4 3) (mat 4 4) (b0 4) A1) (c1 4)) u0v.2
  have htermZ : (termExcessNat W (a, t, u, w) : ℤ) ≤ (termExcessNat W (a1, t1, u1, w1) : ℤ) := by
    exact_mod_cast hterm
  unfold termExcessNat at htermZ ⊢
  have hpenZ : ((penCoord W 0 a1 + penCoord W 1 t1 + penCoord W 2 u1 + penCoord W 3 w1 : ℕ) : ℤ) ≤
      (penCoord W 0 a : ℤ) + (penCoord W 1 t : ℤ) + (penCoord W 2 u : ℤ) + (penCoord W 3 w : ℤ) := by
    push_cast; omega
  linarith

/-- Intersect coordinate intervals with the cap chamber before evaluating
the box price. All eight updates preserve any given chamber member. -/
def boxChamber (D : FastRevData) (a0 a1 t0 t1 u0 u1 w0 w1 : ℕ) : ℤ :=
  let tl := max t0 (max u0 (w0 - u1))
  let th := min t1 (min a1 w1)
  let ul := max u0 (w0 - th)
  let uh := min u1 (min th (w1 / 2))
  let wl := max w0 (max tl (2 * ul))
  let wh := min w1 (th + uh)
  boxUpper D (max a0 tl) a1 tl th ul uh wl wh

lemma reverseExpr_le_boxChamber (W : WindowCert) {a0 a1 t0 t1 u0 u1 w0 w1 a t u w : ℕ}
    (hc : Chamber4 (a,t,u,w))
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (hw0 : w0 ≤ w) (hw1 : w ≤ w1) :
    reverseExpr W (a,t,u,w) ≤ boxChamber (mkFastRevData W) a0 a1 t0 t1 u0 u1 w0 w1 := by
  unfold Chamber4 at hc
  dsimp only at hc
  have htl : max t0 (max u0 (w0 - u1)) ≤ t := by omega
  have hth : t ≤ min t1 (min a1 w1) := by omega
  have hul : max u0 (w0 - min t1 (min a1 w1)) ≤ u := by omega
  have huh : u ≤ min u1 (min (min t1 (min a1 w1)) (w1 / 2)) := by omega
  unfold boxChamber
  exact reverseExpr_le_boxUpper W (by omega) ha1 htl hth hul huh (by omega) (by omega)

/-- Recursive 4D adaptive bisection checker with weights `(2, 1, 3, 16)` and structural `fuel`. -/
def checkBoxFuel (D : FastRevData) (budget : ℤ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a0, a1, t0, t1, u0, u1, w0, w1 =>
    if Nat.ble (t1 + 1) u0 || Nat.ble (a1 + 1) t0 || Nat.ble (w1 + 1) t0 ||
       Nat.ble (w1 + 1) (2 * u0) || Nat.ble (t1 + u1 + 1) w0 then true
    else decide (boxChamber D a0 a1 t0 t1 u0 u1 w0 w1 ≤ budget)
  | f + 1, a0, a1, t0, t1, u0, u1, w0, w1 =>
    if Nat.ble (t1 + 1) u0 || Nat.ble (a1 + 1) t0 || Nat.ble (w1 + 1) t0 ||
       Nat.ble (w1 + 1) (2 * u0) || Nat.ble (t1 + u1 + 1) w0 then true
    else if decide (boxChamber D a0 a1 t0 t1 u0 u1 w0 w1 ≤ budget) then true
    else
      let sa := 2 * (a1 - a0)
      let st := t1 - t0
      let su := 3 * (u1 - u0)
      let sw := 16 * (w1 - w0)
      if Nat.ble st sa && Nat.ble su sa && Nat.ble sw sa then
        let m := (a0 + a1) / 2
        checkBoxFuel D budget f a0 m t0 t1 u0 u1 w0 w1 &&
        checkBoxFuel D budget f (m + 1) a1 t0 t1 u0 u1 w0 w1
      else if Nat.ble su st && Nat.ble sw st then
        let m := (t0 + t1) / 2
        checkBoxFuel D budget f a0 a1 t0 m u0 u1 w0 w1 &&
        checkBoxFuel D budget f a0 a1 (m + 1) t1 u0 u1 w0 w1
      else if Nat.ble sw su then
        let m := (u0 + u1) / 2
        checkBoxFuel D budget f a0 a1 t0 t1 u0 m w0 w1 &&
        checkBoxFuel D budget f a0 a1 t0 t1 (m + 1) u1 w0 w1
      else
        let m := (w0 + w1) / 2
        checkBoxFuel D budget f a0 a1 t0 t1 u0 u1 w0 m &&
        checkBoxFuel D budget f a0 a1 t0 t1 u0 u1 (m + 1) w1

private lemma ble_eq_false_of_lt {x y : ℕ} (h : y < x) : Nat.ble x y = false := by
  cases hb : Nat.ble x y
  · rfl
  · have := Nat.ble_eq.mp hb; omega

lemma checkBoxFuel_sound {W : WindowCert} {budget : ℤ} :
    ∀ {fuel a0 a1 t0 t1 u0 u1 w0 w1 : ℕ} {Xstar : Cap4},
      checkBoxFuel (mkFastRevData W) budget fuel a0 a1 t0 t1 u0 u1 w0 w1 = true →
      Chamber4 Xstar →
      a0 ≤ Xstar.1 → Xstar.1 ≤ a1 →
      t0 ≤ Xstar.2.1 → Xstar.2.1 ≤ t1 →
      u0 ≤ Xstar.2.2.1 → Xstar.2.2.1 ≤ u1 →
      w0 ≤ Xstar.2.2.2 → Xstar.2.2.2 ≤ w1 →
      reverseExpr W Xstar ≤ budget
  | 0, a0, a1, t0, t1, u0, u1, w0, w1, ⟨a, t, u, w⟩, hc, hch, ha0, ha1, ht0, ht1, hu0, hu1, hw0, hw1 => by
    unfold Chamber4 at hch
    dsimp only at hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1
    have b1 := ble_eq_false_of_lt (show u0 < t1 + 1 by omega)
    have b2 := ble_eq_false_of_lt (show t0 < a1 + 1 by omega)
    have b3 := ble_eq_false_of_lt (show t0 < w1 + 1 by omega)
    have b4 := ble_eq_false_of_lt (show 2 * u0 < w1 + 1 by omega)
    have b5 := ble_eq_false_of_lt (show w0 < t1 + u1 + 1 by omega)
    unfold checkBoxFuel at hc
    simp only [b1, b2, b3, b4, b5, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    exact (reverseExpr_le_boxChamber W hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1).trans hc
  | f + 1, a0, a1, t0, t1, u0, u1, w0, w1, ⟨a, t, u, w⟩, hc, hch, ha0, ha1, ht0, ht1, hu0, hu1, hw0, hw1 => by
    unfold Chamber4 at hch
    dsimp only at hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1
    have b1 := ble_eq_false_of_lt (show u0 < t1 + 1 by omega)
    have b2 := ble_eq_false_of_lt (show t0 < a1 + 1 by omega)
    have b3 := ble_eq_false_of_lt (show t0 < w1 + 1 by omega)
    have b4 := ble_eq_false_of_lt (show 2 * u0 < w1 + 1 by omega)
    have b5 := ble_eq_false_of_lt (show w0 < t1 + u1 + 1 by omega)
    unfold checkBoxFuel at hc
    simp only [b1, b2, b3, b4, b5, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hbox : boxChamber (mkFastRevData W) a0 a1 t0 t1 u0 u1 w0 w1 ≤ budget
    · exact (reverseExpr_le_boxChamber W hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1).trans hbox
    · rw [decide_eq_false hbox] at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      split_ifs at hc with h1 h2 h3
      · simp only [Bool.and_eq_true] at hc
        by_cases hm : a ≤ (a0 + a1) / 2
        · exact checkBoxFuel_sound hc.1 hch ha0 hm ht0 ht1 hu0 hu1 hw0 hw1
        · exact checkBoxFuel_sound hc.2 hch (by dsimp only; omega) ha1 ht0 ht1 hu0 hu1 hw0 hw1
      · simp only [Bool.and_eq_true] at hc
        by_cases hm : t ≤ (t0 + t1) / 2
        · exact checkBoxFuel_sound hc.1 hch ha0 ha1 ht0 hm hu0 hu1 hw0 hw1
        · exact checkBoxFuel_sound hc.2 hch ha0 ha1 (by dsimp only; omega) ht1 hu0 hu1 hw0 hw1
      · simp only [Bool.and_eq_true] at hc
        by_cases hm : u ≤ (u0 + u1) / 2
        · exact checkBoxFuel_sound hc.1 hch ha0 ha1 ht0 ht1 hu0 hm hw0 hw1
        · exact checkBoxFuel_sound hc.2 hch ha0 ha1 ht0 ht1 (by dsimp only; omega) hu1 hw0 hw1
      · simp only [Bool.and_eq_true] at hc
        by_cases hm : w ≤ (w0 + w1) / 2
        · exact checkBoxFuel_sound hc.1 hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hm
        · exact checkBoxFuel_sound hc.2 hch ha0 ha1 ht0 ht1 hu0 hu1 (by dsimp only; omega) hw1

private lemma mkFastRevData_u1t (W : WindowCert) :
    (mkFastRevData W).u1t = (curOfOnes W.ones ⟨1, by decide⟩).1.2.1 := rfl
private lemma mkFastRevData_u1u (W : WindowCert) :
    (mkFastRevData W).u1u = (curOfOnes W.ones ⟨1, by decide⟩).1.2.2.1 := rfl
private lemma mkFastRevData_u1w (W : WindowCert) :
    (mkFastRevData W).u1w = (curOfOnes W.ones ⟨1, by decide⟩).1.2.2.2 := rfl

theorem reverse_check_boxes_of_data {W : WindowCert} {D : FastRevData} {budget : ℤ}
    (hD : mkFastRevData W = D)
    (hc : checkBoxFuel D budget 20 0 D.u1d 0 D.u1t 0 D.u1u 0 D.u1w = true)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExpr W Xstar ≤ budget :=
  checkBoxFuel_sound (hD ▸ hc) hch
    (Nat.zero_le _) (by rw [mkFastRevData_u1d]; exact hle.1)
    (Nat.zero_le _) (by rw [mkFastRevData_u1t]; exact hle.2.1)
    (Nat.zero_le _) (by rw [mkFastRevData_u1u]; exact hle.2.2.1)
    (Nat.zero_le _) (by rw [mkFastRevData_u1w]; exact hle.2.2.2)

theorem reverse_check_cut {W : WindowCert} {D0 D1 : FastRevData} {budget : ℤ}
    (hD0 : mkFastRevData { W with tight := false } = D0)
    (hD1 : mkFastRevData { W with tight := true } = D1)
    (hl : checkBoxFuel D0 budget 23 0 D0.u1d 0 D0.u1t 0 (cutLevel W - 1) 0 D0.u1w = true)
    (hu : checkBoxFuel D1 budget 23 0 D1.u1d 0 D1.u1t (cutLevel W) D1.u1u 0 D1.u1w = true)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt W Xstar) Xstar ≤ budget := by
  by_cases ht : cutLevel W ≤ Xstar.2.2.1
  · rw [priceAt, decide_eq_true ht]
    exact checkBoxFuel_sound (W := { W with tight := true }) (hD1 ▸ hu) hch
      (Nat.zero_le _) (by rw [mkFastRevData_u1d]; exact hle.1)
      (Nat.zero_le _) (by rw [mkFastRevData_u1t]; exact hle.2.1)
      ht (by rw [mkFastRevData_u1u]; exact hle.2.2.1)
      (Nat.zero_le _) (by rw [mkFastRevData_u1w]; exact hle.2.2.2)
  · rw [priceAt, decide_eq_false ht]
    exact checkBoxFuel_sound (W := { W with tight := false }) (hD0 ▸ hl) hch
      (Nat.zero_le _) (by rw [mkFastRevData_u1d]; exact hle.1)
      (Nat.zero_le _) (by rw [mkFastRevData_u1t]; exact hle.2.1)
      (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by rw [mkFastRevData_u1w]; exact hle.2.2.2)


/-! ### 4. Complete Computable Window Guards (`reverseGuardsBool`) -/

/-- Exact computable guard check for a 10-row 4-cap window (row chamber/g-checks, Stage-2 slope
fallback guard, `Anchor25Q` row-8/row-9 bounds, and `pairGuardsBool` on stages 1..9 + 3 tiers). -/
def reverseGuardsBool (W : WindowCert) : Bool :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let u1 := cur ⟨1, by decide⟩
  let u9 := cur ⟨9, by decide⟩
  let r2 := W.ones ⟨2, by decide⟩
  let r8 := W.ones ⟨8, by decide⟩
  let r9 := W.ones ⟨9, by decide⟩
  let c2 := cap4OfRow r2.D r2.w r2.t r2.u
  let W8 := r8.S * T7000 + W.hi * (r8.D + r8.w)
  let hMax := if isHiWindow W then 4500000 else 3930000
  let dMax := if isHiWindow W then 32 else 28
  let wMax := if isHiWindow W then 10 else 9
  let uMax := if isHiWindow W then 4 else 3
  -- Static weight caps for `H0` and `H1`:
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  -- Chamber & `< p7000` checks on `h0`, `h1`, and all 10 one-pole rows:
  decide (W.h0.u ≤ W.h0.t ∧ W.h0.t ≤ W.h0.D ∧ W.h0.t ≤ W.h0.w ∧ 2 * W.h0.u ≤ W.h0.w ∧ W.h0.D < p7000) &&
  decide (W.h1.u ≤ W.h1.t ∧ W.h1.t ≤ W.h1.D ∧ W.h1.t ≤ W.h1.w ∧ 2 * W.h1.u ≤ W.h1.w ∧ W.h1.D < p7000) &&
  decide (∀ j : Fin 10,
    (W.ones j).u ≤ (W.ones j).t ∧ (W.ones j).t ≤ (W.ones j).D ∧
    (W.ones j).t ≤ (W.ones j).w ∧ 2 * (W.ones j).u ≤ (W.ones j).w ∧ (W.ones j).D < p7000 ∧
    ((cur j).1.2.2.1 ≤ (cur j).1.2.1 ∧ (cur j).1.2.1 ≤ (cur j).1.1 ∧
     max (cur j).1.2.1 (2 * (cur j).1.2.2.1) ≤ (cur j).1.2.2.2 ∧
     (cur j).1.2.2.2 ≤ (cur j).1.2.1 + (cur j).1.2.2.1)) &&
  decide ((W.ones 0).S * T7000 + W.hi * ((W.ones 0).D + (W.ones 0).w) < p7000) &&
  -- Exact `g` sequence: `g_0 = 0`, `g_1 = 1`, ..., `g_8 = 8`, `g_9 = 1`:
  decide ((W.ones 0).g = 0 ∧ (W.ones 1).g = 1 ∧ (W.ones 2).g = 2 ∧ (W.ones 3).g = 3 ∧
    (W.ones 4).g = 4 ∧ (W.ones 5).g = 5 ∧ (W.ones 6).g = 6 ∧ (W.ones 7).g = 7 ∧
    (W.ones 8).g = 8 ∧ (W.ones 9).g = 1) &&
  decide ((W.ones 0).A < p7000) &&
  -- Stage-2 moving slope fallback guard (`u_1 + (0, 1, 1, 1) ≤ cap(ones 2)` and `u_1.A ≤ (ones 2).A`):
  decide (u1.1.1 ≤ c2.1 ∧ u1.1.2.1 + 1 ≤ c2.2.1 ∧ u1.1.2.2.1 + 1 ≤ c2.2.2.1 ∧
    u1.1.2.2.2 + 1 ≤ c2.2.2.2 ∧ u1.2 ≤ r2.A) &&
  -- LO/HI window boundary & Anchor25Q ceiling bounds from row 8 (`g = 8`) + row 9 (`g = 1`, `A ≤ 398`):
  decide (1401 ≤ W.lo ∧ W.hi ≤ 3539 ∧ (W.hi ≤ 2600 ∨ (2601 ≤ W.lo ∧ (W.hi ≤ 3460 ∨ 3461 ≤ W.lo)))) &&
  decide (r8.D / 9 ≤ dMax ∧ r8.w / 9 ≤ wMax ∧ r8.u / 9 ≤ uMax ∧ r9.A / 2 ≤ 398 ∧
    (W8 - 1) / 9 ≤ hMax ∧ u9.2 ≤ 398) &&
  -- `pairGuardsBool` on stages 1..9:
  (pairGuardsBool k (cur 0) (rowClass4 (W.ones 1)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
    pairGuardsBool k (cur 0) (qHat (rowClass4 (W.ones 1)).1 (cutPoint W), (W.ones 1).A)
      C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g) &&
  pairGuardsBool k (cur ⟨1, by decide⟩) (rowClass4 (W.ones 2)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨2, by decide⟩) (rowClass4 (W.ones 3)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨3, by decide⟩) (rowClass4 (W.ones 4)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨4, by decide⟩) (rowClass4 (W.ones 5)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨5, by decide⟩) (rowClass4 (W.ones 6)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨6, by decide⟩) (rowClass4 (W.ones 7)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨7, by decide⟩) (rowClass4 (W.ones 8)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨8, by decide⟩) (rowClass4 (W.ones 9)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  -- `pairGuardsBool` on all 3 terminal tiers (`Tier A`, `Tier B1`, `Tier B2`):
  pairGuardsBool k u9 (tierPartnerCap (tierABank W) u9) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (tierB1Max W) (tierPartnerCap (tierB1Bank W) (tierB1Max W)) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k tierB2Max (tierPartnerCap (tierB2Bank W) tierB2Max) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g


/-- Change the geometric caps used by the pair estimate after removing static content.
The degrees in z and the two Hasse orders stay unchanged. -/
def movingRow (r : BankRow) (c : Cap4) : BankRow :=
  { r with D := c.1, t := c.2.1, u := c.2.2.1, w := c.2.2.2 }

def movingWindow (W : WindowCert) (a b : Cap4) : WindowCert :=
  { W with h0 := movingRow W.h0 a, h1 := movingRow W.h1 b }

/-- Each allowed split of the two auxiliary donors admits a price certificate.
The box checker includes a fixed charge for its moving comparison caps. Replace
that charge by the one for the static caps when comparing with the total budget. -/
def PriceCover (W : WindowCert) (budget : ℕ) : Prop :=
  ∀ (s₀ m₀ s₁ m₁ : Cap4),
    Chamber4 s₀ → Chamber4 m₀ → Chamber4 s₁ → Chamber4 m₁ →
    leCap4 (addCap4 s₀ m₀) (rowClass4 W.h0).1 →
    leCap4 (addCap4 s₁ m₁) (rowClass4 W.h1).1 →
    ∃ (a b f g : Cap4) (limit : ℕ),
      let V := movingWindow W a b
      leCap4 s₀ f ∧ leCap4 s₁ g ∧
      leCap4 m₀ (rowClass4 V.h0).1 ∧ leCap4 m₁ (rowClass4 V.h1).1 ∧
      Chamber4 f ∧ Chamber4 g ∧ f.1 < p7000 ∧ g.1 < p7000 ∧
      fixedCostNat (b7000 + V.hi) V.ones f g + limit ≤
        budget + fixedCostNat (b7000 + V.hi) V.ones (rowClass4 V.h0).1 (rowClass4 V.h1).1 ∧
      reverseGuardsBool V = true ∧
      ∀ {Xstar : Cap4}, Chamber4 Xstar →
        leCap4 Xstar (curOfOnes V.ones ⟨1, by decide⟩).1 →
        reverseExpr (priceAt V Xstar) Xstar ≤ (limit : ℤ)

end Koala7014.ReverseCheck
