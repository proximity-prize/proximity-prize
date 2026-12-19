import ProximityPrize.SubmissionLower.CascadePair7014
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.20 cover adds
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Stage-1 Reverse Cofactor Assignment & 5-Bucket Terminal Evaluator (`ReverseCheck7014.lean`)

Provides the pure-`Int` computable Stage-1 reverse cofactor assignment bound (`thm:reverse`)
with 5-bucket Tier-B2 (`n2`) cofactor stripping across stages `3..9` and zero-knapsack
3-tier terminal excess (`Tier A`, `Tier B1`, `Tier B2`) over all 10 one-pole rows of a
`WindowCert`, together with its exact 4D adaptive box checker `checkBoxFuel` and soundness
theorems `reverse_check_cut_n2` / `reverse_check_hi_only_n2`.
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

/-! ### 1. Row-to-Cap4 Conversions, Cofactor Projections, and `n2`-Indexed Prefix-Max Rates -/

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

lemma qHat_antitone {q1 X1 X2 : Cap4} (h : leCap4 X1 X2) :
    leCap4 (qHat q1 X2) (qHat q1 X1) := by
  unfold leCap4 at h ⊢
  unfold qHat
  dsimp only at h ⊢
  have hwdiv : (q1.2.2.2 - 2 * X2.2.2.2) / 2 ≤ (q1.2.2.2 - 2 * X1.2.2.2) / 2 :=
    Nat.div_le_div_right (by omega)
  omega

/-- General multiplicity-`m` chamber cofactor cap `qHatM(q, m, X0)` after stripping `D_B2^m` of cap `≥ m * X0`. -/
def qHatM (q : Cap4) (m : ℕ) (X0 : Cap4) : Cap4 :=
  let d' := q.1 - m * X0.1
  let t' := q.2.1 - m * X0.2.1
  let u' := q.2.2.1 - m * X0.2.2.1
  let w' := q.2.2.2 - m * X0.2.2.2
  let th := min (min d' t') w'
  let uh := min u' (min th (w' / 2))
  let wh := min w' (th + uh)
  (d', th, uh, wh)

lemma chamber4_qHatM (q : Cap4) (m : ℕ) (X0 : Cap4) : Chamber4 (qHatM q m X0) := by
  unfold Chamber4 qHatM
  dsimp only
  omega

lemma leCap4_qHatM {q X0 cP : Cap4} {m : ℕ} (hP : Chamber4 cP)
    (hd : cP.1 + m * X0.1 ≤ q.1)
    (ht : cP.2.1 + m * X0.2.1 ≤ q.2.1)
    (hu : cP.2.2.1 + m * X0.2.2.1 ≤ q.2.2.1)
    (hw : cP.2.2.2 + m * X0.2.2.2 ≤ q.2.2.2) :
    leCap4 cP (qHatM q m X0) := by
  unfold Chamber4 at hP
  unfold leCap4 qHatM
  dsimp only at hP ⊢
  omega

/-- Lower bound `(6*n2, n2, n2, 2*n2)` on the combined 4-cap of `n2` terminal Tier-B2 primes (`6 ≤ d ≤ 7, w = 2, u = 1`). -/
def x9Lb (n2 : ℕ) : Cap4 :=
  (6 * n2, n2, n2, 2 * n2)

/-- Band indicator (`true` for HI band `2601 ≤ W.lo`, `false` for LO band `W.hi ≤ 2600`). -/
def isHiWindow (W : WindowCert) : Bool := decide (2601 ≤ W.lo)

/-- Maximum feasible number of HI terminal Tier-B2 primes (`0` on LO windows). -/
def maxN2 (W : WindowCert) : ℕ :=
  if isHiWindow W then
    let u9 := curOfOnes W.ones ⟨9, by decide⟩
    min u9.1.2.2.1 (u9.1.1 / 6)
  else 0

/-- Stage-`s` partner class after stripping `D_B2^(g_s + 1)` on stages `3 ≤ s ≤ 9` when `0 < n2`. -/
def stagePartnerN2 (ones : Fin 10 → BankRow) (n2 : ℕ) (s : Fin 10) : Class4 :=
  let r := ones s
  let q := cap4OfRow r.D r.w r.t r.u
  if 3 ≤ s.1 ∧ 0 < n2 then (qHatM q (r.g + 1) (x9Lb n2), r.A) else (q, r.A)

/-- Raw axis rate vector `b_s : Fin 5 → ℕ` for stage `s ∈ Fin 10` given `n2` Tier-B2 survivors:
- `s = 0`: static positive-`E` surface rate `csConst k * M4(e_i, p_0, p_0)` (0 on axis 4).
- `1 ≤ s ≤ 9`: `pairRatesNat k (curOfOnes ones (s - 1)) (stagePartnerN2 ones n2 s) ...`. -/
def rawRateN2 (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) : Fin 5 → ℕ :=
  if hs : s.1 = 0 then
    let p0 := cap4OfRow (ones 0).D (ones 0).w (ones 0).t (ones 0).u
    fun i => csConst k * (M4 (eAxis i).1 p0 p0).toNat
  else
    pairRatesNat k (curOfOnes ones ⟨s.1 - 1, by omega⟩) (stagePartnerN2 ones n2 s) C0 B0 g0 C1 B1 g1

/-- Prefix-max rate `c_s = max_{0 ≤ r ≤ s} b_r` for `s ∈ Fin 10` given `n2`. -/
def prefixMaxAuxN2 (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) : ℕ → Fin 5 → ℕ
  | 0 => rawRateN2 k ones n2 C0 B0 g0 C1 B1 g1 0
  | j + 1 =>
    let prev := prefixMaxAuxN2 k ones n2 C0 B0 g0 C1 B1 g1 j
    if hj : j + 1 < 10 then
      fun i => max (prev i) (rawRateN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i)
    else prev

def prefixMaxN2 (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) : Fin 5 → ℕ :=
  prefixMaxAuxN2 k ones n2 C0 B0 g0 C1 B1 g1 s.1

lemma prefixMaxN2_zero (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) :
    prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 0 = rawRateN2 k ones n2 C0 B0 g0 C1 B1 g1 0 := rfl

lemma prefixMaxN2_succ (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (j : ℕ) (hj : j + 1 < 10) (i : Fin 5) :
    prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i =
      max (prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j, by omega⟩ i)
          (rawRateN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i) := by
  simp only [prefixMaxN2, prefixMaxAuxN2, dite_eq_left hj]

lemma rawRateN2_le_prefixMaxN2 (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (s : Fin 10) (i : Fin 5) :
    rawRateN2 k ones n2 C0 B0 g0 C1 B1 g1 s i ≤ prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 s i := by
  rcases s with ⟨s, hs⟩
  cases s with
  | zero => exact le_rfl
  | succ j => rw [prefixMaxN2_succ k ones n2 C0 B0 g0 C1 B1 g1 j hs i]; exact le_max_right _ _

lemma prefixMaxN2_mono (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) (j : ℕ) (hj : j + 1 < 10) (i : Fin 5) :
    prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j, by omega⟩ i ≤
      prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i := by
  rw [prefixMaxN2_succ k ones n2 C0 B0 g0 C1 B1 g1 j hj i]; exact le_max_left _ _

/-- Fixed stripping + primary lower/z-only/moving-value cost `C_fix`. -/
def fixedCostNat (k : ℕ) (ones : Fin 10 → BankRow) (C0 C1 : Cap4) : ℕ :=
  let p0 := cap4OfRow (ones 0).D (ones 0).w (ones 0).t (ones 0).u
  let a0 := (ones 0).A
  csConst k * ((J4 C0).toNat + (J4 C1).toNat) +
    cpConst k * (p0.1 * p0.1 + C0.1 * C0.1 + C1.1 * C1.1) + 2 * a0 + p7000 * p0.1

/-- Standard provisional Abel base `B = C_fix + c_1 · u_0 + ∑_{s=2}^9 (c_s - c_{s-1}) · u_{s-1}` given `n2`. -/
def provBaseNatN2 (k : ℕ) (ones : Fin 10 → BankRow) (n2 : ℕ) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) : ℕ :=
  let cur := curOfOnes ones
  let c := prefixMaxN2 k ones n2 C0 B0 g0 C1 B1 g1
  fixedCostNat k ones C0 C1 +
    (∑ i : Fin 5, c ⟨1, by decide⟩ i * coord5 (cur 0) i) +
    ∑ j : Fin 8, ∑ i : Fin 5,
      (c ⟨j.1 + 2, by omega⟩ i - c ⟨j.1 + 1, by omega⟩ i) * coord5 (cur ⟨j.1 + 1, by omega⟩) i

/-! ### 2. Three-Tier Terminal Excess (`Tier A`, `Tier B1`, `Tier B2`) & Reverse Objective -/

/-- Tier parameters `(tA, tB1, tB2, mB1, mB2, excHi)` matching `Anchor25QCertTypes.tierBankLo/Hi`.
Each tier bank `(D, w, u, A)` yields partner cap `((D + m_d, w + m_w, u + m_u, w + m_w), A + m_a)`
matching `TriWeightedAmbient (D + d) (w + r) (w + r) (u + h) (A + a - 1)`. -/
def tierABank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiWindow W then (282, 94, 43, 4000000) else (210, 71, 31, 4000000)

def tierB1Bank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiWindow W then (390, 106, 53, 4000000) else (360, 108, 48, 5400000)

def tierB2Bank (W : WindowCert) : ℕ × ℕ × ℕ × ℕ :=
  if isHiWindow W then (374, 128, 54, 6000000) else (265, 92, 39, 4000000)

def tierB1Max : Class4 := ((5, 2, 1, 2), 398)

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

/-- Excess vector `exA : Fin 5 → ℕ` for Tier A above `c_9`, residual scalar per-prime excess `EB : ℕ`
(`EB1` on HI windows, `max EB1 EB2` on LO windows), and Tier-B2 scalar per-prime excess `EB2 : ℕ`. -/
def termParamsN2 (W : WindowCert) (n2 : ℕ) : (Fin 5 → ℕ) × ℕ × ℕ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let u9 := curOfOnes W.ones ⟨9, by decide⟩
  let c9 := prefixMaxN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨9, by decide⟩
  let rA := pairRatesNat k u9 (tierPartnerCap (tierABank W) u9) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let rB1 := pairRatesNat k tierB1Max (tierPartnerCap (tierB1Bank W) tierB1Max) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let rB2 := pairRatesNat k tierB2Max (tierPartnerCap (tierB2Bank W) tierB2Max) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let exA : Fin 5 → ℕ := fun i => rA i - c9 i
  let EB1 := (∑ i : Fin 5, (rB1 i - c9 i) * coord5 tierB1Max i) + tierHiExc W
  let EB2 := (∑ i : Fin 5, (rB2 i - c9 i) * coord5 tierB2Max i) + tierHiExc W
  (exA, if isHiWindow W then EB1 else max EB1 EB2, EB2)

/-- Zero-knapsack residual terminal excess over `uB ∈ 0..k` at residual cap `(r0m, r1m, r2m, r3m, u9a)`. -/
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

/-- Total 3-tier terminal excess given `n2` Tier-B2 survivors and total Stage-1 surviving cap `Xstar`. -/
def termExcessNatN2 (W : WindowCert) (n2 : ℕ) (Xstar : Cap4) : ℕ :=
  let u9 := curOfOnes W.ones ⟨9, by decide⟩
  let tp := termParamsN2 W n2
  let exA := tp.1
  let EB := tp.2.1
  let EB2 := tp.2.2
  let r0 := min u9.1.1 Xstar.1 - 6 * n2
  let r1 := min u9.1.2.1 Xstar.2.1 - n2
  let r2 := min u9.1.2.2.1 Xstar.2.2.1 - n2
  let r3 := min u9.1.2.2.2 Xstar.2.2.2 - 2 * n2
  let r4 := u9.2 - n2
  let remTerm := match r2 with
    | 0 => 0
    | k + 1 => max ((k + 1) * EB) (termExcessAux r0 r1 (k + 1) r3 r4 (exA 0) (exA 1) (exA 2) (exA 3) (exA 4) EB k)
  n2 * EB2 + remTerm

lemma termExcessNatN2_mono (W : WindowCert) (n2 : ℕ) {X1 X2 : Cap4} (h : leCap4 X1 X2) :
    termExcessNatN2 W n2 X1 ≤ termExcessNatN2 W n2 X2 := by
  unfold termExcessNatN2
  dsimp only
  refine Nat.add_le_add_left ?_ _
  have hr0 : min (curOfOnes W.ones ⟨9, by decide⟩).1.1 X1.1 - 6 * n2 ≤
      min (curOfOnes W.ones ⟨9, by decide⟩).1.1 X2.1 - 6 * n2 :=
    Nat.sub_le_sub_right (min_le_min le_rfl h.1) _
  have hr1 : min (curOfOnes W.ones ⟨9, by decide⟩).1.2.1 X1.2.1 - n2 ≤
      min (curOfOnes W.ones ⟨9, by decide⟩).1.2.1 X2.2.1 - n2 :=
    Nat.sub_le_sub_right (min_le_min le_rfl h.2.1) _
  have hr2 : min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.1 X1.2.2.1 - n2 ≤
      min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.1 X2.2.2.1 - n2 :=
    Nat.sub_le_sub_right (min_le_min le_rfl h.2.2.1) _
  have hr3 : min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.2 X1.2.2.2 - 2 * n2 ≤
      min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.2 X2.2.2.2 - 2 * n2 :=
    Nat.sub_le_sub_right (min_le_min le_rfl h.2.2.2) _
  generalize h1 : min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.1 X1.2.2.1 - n2 = m1 at hr2 ⊢
  generalize h2 : min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.1 X2.2.2.1 - n2 = m2 at hr2 ⊢
  cases m1 with
  | zero => exact Nat.zero_le _
  | succ k1 =>
    cases m2 with
    | zero => omega
    | succ k2 =>
      refine max_le_max (Nat.mul_le_mul_right _ hr2) ?_
      exact termExcessAux_mono hr0 hr1 hr2 hr3 (Nat.le_of_succ_le_succ hr2)

/-- Stage-2..9 penalty `p_i(x) = ∑_{s=2}^9 (c_s[i] - c_{s-1}[i]) * (u_{s-1}[i] - x)` given `n2`. -/
def penCoordN2 (W : WindowCert) (n2 : ℕ) (i : Fin 4) (x : ℕ) : ℕ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let c := prefixMaxN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  ∑ j : Fin 8,
    (c ⟨j.1 + 2, by omega⟩ i.castSucc - c ⟨j.1 + 1, by omega⟩ i.castSucc) *
      (coord5 (cur ⟨j.1 + 1, by omega⟩) i.castSucc - x)

lemma penCoordN2_antitone (W : WindowCert) (n2 : ℕ) (i : Fin 4) {x x' : ℕ} (h : x ≤ x') :
    penCoordN2 W n2 i x' ≤ penCoordN2 W n2 i x :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)

/-- A surviving divisor of `u`-degree at least `c` contributes at least `(c, c, c, 2*c)` in the chamber. -/
def cutLevel (W : WindowCert) : ℕ := if isHiWindow W then 3 else 1

def cutPoint (W : WindowCert) : Cap4 :=
  (cutLevel W, cutLevel W, cutLevel W, 2 * cutLevel W)

/-- Coordinatewise lower bound on `Xstar` combining `x9Lb n2` and (when `W.tight`) `cutPoint W`. -/
def lbPointN2 (W : WindowCert) (n2 : ℕ) : Cap4 :=
  let x9 := x9Lb n2
  if W.tight then
    let c := cutPoint W
    (max x9.1 c.1, max x9.2.1 c.2.1, max x9.2.2.1 c.2.2.1, max x9.2.2.2 c.2.2.2)
  else x9

/-- Comparison cap for Stage-1 cofactor `P` given `W.tight` and `n2`. -/
def comparisonN2 (W : WindowCert) (n2 : ℕ) (q : Cap4) : Cap4 :=
  qHat q (lbPointN2 W n2)

def priceAt (W : WindowCert) (x : Cap4) : WindowCert :=
  { W with tight := decide (cutLevel W ≤ x.2.2.1) }

/-- Exact Stage-1 reverse-assignment objective `reverseExprN2 W n2 Xstar : ℤ`. -/
def reverseExprN2 (W : WindowCert) (n2 : ℕ) (Xstar : Cap4) : ℤ :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let u0 := cur 0
  let q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  let A1 := (W.ones 1).A
  let y : Class4 := (qHat q1 Xstar, A1)
  let b0 := rawRateN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  let c1 := prefixMaxN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨1, by decide⟩
  let mat := pairMatInt k u0 (comparisonN2 W n2 q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let ai (i : Fin 5) : ℤ :=
    max (b0 i : ℤ) (∑ j : Fin 5, mat i j * (coord5 y j : ℤ))
  (provBaseNatN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g : ℤ) +
    (termExcessNatN2 W n2 Xstar : ℤ) -
    (penCoordN2 W n2 0 Xstar.1 : ℤ) - (penCoordN2 W n2 1 Xstar.2.1 : ℤ) -
    (penCoordN2 W n2 2 Xstar.2.2.1 : ℤ) - (penCoordN2 W n2 3 Xstar.2.2.2 : ℤ) +
    (ai 0 - (c1 0 : ℤ)) * ((u0.1.1 - Xstar.1 : ℕ) : ℤ) +
    (ai 1 - (c1 1 : ℤ)) * ((u0.1.2.1 - Xstar.2.1 : ℕ) : ℤ) +
    (ai 2 - (c1 2 : ℤ)) * ((u0.1.2.2.1 - Xstar.2.2.1 : ℕ) : ℤ) +
    (ai 3 - (c1 3 : ℤ)) * ((u0.1.2.2.2 - Xstar.2.2.2 : ℕ) : ℤ) +
    max (0 : ℤ) (ai 4 - (c1 4 : ℤ)) * (u0.2 : ℤ)

/-! ### 3. Fast Precomputed Kernel 4D Box Checker (`FastRevData`, `boxUpper`, `checkBoxFuel`) -/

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

/-- Flattened precomputed parameters for fast pure-`Int` kernel evaluation over `(a, t, u, w)` at fixed `n2`. -/
structure FastRevData where
  B : ℤ
  n2 : ℕ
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
  EB2 : ℕ
  p0 : Pen8
  p1 : Pen8
  p2 : Pen8
  p3 : Pen8
  deriving DecidableEq

def mkFastRevDataN2 (W : WindowCert) (n2 : ℕ) : FastRevData :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let u0 := cur 0
  let u1 := cur ⟨1, by decide⟩
  let u9 := cur ⟨9, by decide⟩
  let q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  let A1 := (W.ones 1).A
  let b0 := rawRateN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  let c := prefixMaxN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let c1 := c ⟨1, by decide⟩
  let m := pairMatInt k u0 (comparisonN2 W n2 q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  let tp := termParamsN2 W n2
  let exA := tp.1
  let EB := tp.2.1
  let EB2 := tp.2.2
  let mkP (i : Fin 4) : Pen8 :=
    { dc2 := c ⟨2, by decide⟩ i.castSucc - c ⟨1, by decide⟩ i.castSucc, u2 := coord5 (cur ⟨1, by decide⟩) i.castSucc
      dc3 := c ⟨3, by decide⟩ i.castSucc - c ⟨2, by decide⟩ i.castSucc, u3 := coord5 (cur ⟨2, by decide⟩) i.castSucc
      dc4 := c ⟨4, by decide⟩ i.castSucc - c ⟨3, by decide⟩ i.castSucc, u4 := coord5 (cur ⟨3, by decide⟩) i.castSucc
      dc5 := c ⟨5, by decide⟩ i.castSucc - c ⟨4, by decide⟩ i.castSucc, u5 := coord5 (cur ⟨4, by decide⟩) i.castSucc
      dc6 := c ⟨6, by decide⟩ i.castSucc - c ⟨5, by decide⟩ i.castSucc, u6 := coord5 (cur ⟨5, by decide⟩) i.castSucc
      dc7 := c ⟨7, by decide⟩ i.castSucc - c ⟨6, by decide⟩ i.castSucc, u7 := coord5 (cur ⟨6, by decide⟩) i.castSucc
      dc8 := c ⟨8, by decide⟩ i.castSucc - c ⟨7, by decide⟩ i.castSucc, u8 := coord5 (cur ⟨7, by decide⟩) i.castSucc
      dc9 := c ⟨9, by decide⟩ i.castSucc - c ⟨8, by decide⟩ i.castSucc, u9 := coord5 (cur ⟨8, by decide⟩) i.castSucc }
  { B := (provBaseNatN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g : ℤ)
    n2 := n2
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
    e0 := exA 0, e1 := exA 1, e2 := exA 2, e3 := exA 3, e4 := exA 4, EB := EB, EB2 := EB2
    p0 := mkP 0, p1 := mkP 1, p2 := mkP 2, p3 := mkP 3 }

/-- Evaluate a flat 8-term penalty struct at `x` with zero overhead. -/
def evalPen8 (p : Pen8) (x : ℕ) : ℕ :=
  p.dc2 * (p.u2 - x) + p.dc3 * (p.u3 - x) + p.dc4 * (p.u4 - x) + p.dc5 * (p.u5 - x) +
  p.dc6 * (p.u6 - x) + p.dc7 * (p.u7 - x) + p.dc8 * (p.u8 - x) + p.dc9 * (p.u9 - x)

lemma evalPen8_mkFastRevDataN2 (W : WindowCert) (n2 : ℕ) (i : Fin 4) (x : ℕ) :
    evalPen8 (match i with
      | ⟨0, _⟩ => (mkFastRevDataN2 W n2).p0
      | ⟨1, _⟩ => (mkFastRevDataN2 W n2).p1
      | ⟨2, _⟩ => (mkFastRevDataN2 W n2).p2
      | ⟨3, _⟩ => (mkFastRevDataN2 W n2).p3) x = penCoordN2 W n2 i x := by
  fin_cases i <;>
    (unfold evalPen8 penCoordN2 mkFastRevDataN2; rw [Fin.sum_univ_eight]; rfl)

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

/-- Fast kernel-native `termExcessNatN2` at upper corner `(a1, t1, u1, w1)`. -/
def termFastN2 (D : FastRevData) (a1 t1 u1 w1 : ℕ) : ℕ :=
  let r0m := nmin D.u9d a1 - 6 * D.n2
  let r1m := nmin D.u9t t1 - D.n2
  let r2m := nmin D.u9u u1 - D.n2
  let r3m := nmin D.u9w w1 - 2 * D.n2
  let r4m := D.u9a - D.n2
  let remTerm := match r2m with
    | 0 => 0
    | k + 1 => max ((k + 1) * D.EB) (termExcessFast r0m r1m (k + 1) r3m r4m D.e0 D.e1 D.e2 D.e3 D.e4 D.EB k)
  D.n2 * D.EB2 + remTerm

lemma termFastN2_eq (W : WindowCert) (n2 a1 t1 u1 w1 : ℕ) :
    termFastN2 (mkFastRevDataN2 W n2) a1 t1 u1 w1 = termExcessNatN2 W n2 (a1, t1, u1, w1) := by
  unfold termFastN2 termExcessNatN2
  dsimp only [mkFastRevDataN2]
  simp only [nmin_eq]
  congr 1
  generalize min (curOfOnes W.ones ⟨9, by decide⟩).1.2.2.1 u1 - n2 = r2m
  cases r2m with
  | zero => rfl
  | succ k =>
    dsimp only
    rw [termExcessFast_eq]

/-- Sound upper bound on `reverseExprN2 W n2 (a, t, u, w)` over the 4D box `[a0,a1] × [t0,t1] × [u0,u1] × [w0,w1]`. -/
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
  let term := termFastN2 D a1 t1 u1 w1
  let pen := evalPen8 D.p0 a1 + evalPen8 D.p1 t1 + evalPen8 D.p2 u1 + evalPen8 D.p3 w1
  D.B + (term : ℤ) - (pen : ℤ) +
    imulBound (ai0 - D.c10) (D.u0d - a1) (D.u0d - a0) +
    imulBound (ai1 - D.c11) (D.u0t - t1) (D.u0t - t0) +
    imulBound (ai2 - D.c12) (D.u0u - u1) (D.u0u - u0) +
    imulBound (ai3 - D.c13) (D.u0w - w1) (D.u0w - w0) +
    iposMul (ai4 - D.c14) D.u0a

lemma reverseExprN2_le_boxUpper (W : WindowCert) (n2 : ℕ) {a0 a1 t0 t1 u0 u1 w0 w1 a t u w : ℕ}
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (hw0 : w0 ≤ w) (hw1 : w ≤ w1) :
    reverseExprN2 W n2 (a, t, u, w) ≤ boxUpper (mkFastRevDataN2 W n2) a0 a1 t0 t1 u0 u1 w0 w1 := by
  have hterm : termExcessNatN2 W n2 (a, t, u, w) ≤ termExcessNatN2 W n2 (a1, t1, u1, w1) :=
    termExcessNatN2_mono W n2 ⟨ha1, ht1, hu1, hw1⟩
  have hp0 : penCoordN2 W n2 0 a1 ≤ penCoordN2 W n2 0 a := penCoordN2_antitone W n2 0 ha1
  have hp1 : penCoordN2 W n2 1 t1 ≤ penCoordN2 W n2 1 t := penCoordN2_antitone W n2 1 ht1
  have hp2 : penCoordN2 W n2 2 u1 ≤ penCoordN2 W n2 2 u := penCoordN2_antitone W n2 2 hu1
  have hp3 : penCoordN2 W n2 3 w1 ≤ penCoordN2 W n2 3 w := penCoordN2_antitone W n2 3 hw1
  unfold reverseExprN2 boxUpper
  rw [termFastN2_eq W n2 a1 t1 u1 w1,
    show evalPen8 (mkFastRevDataN2 W n2).p0 a1 = penCoordN2 W n2 0 a1 from evalPen8_mkFastRevDataN2 W n2 0 a1,
    show evalPen8 (mkFastRevDataN2 W n2).p1 t1 = penCoordN2 W n2 1 t1 from evalPen8_mkFastRevDataN2 W n2 1 t1,
    show evalPen8 (mkFastRevDataN2 W n2).p2 u1 = penCoordN2 W n2 2 u1 from evalPen8_mkFastRevDataN2 W n2 2 u1,
    show evalPen8 (mkFastRevDataN2 W n2).p3 w1 = penCoordN2 W n2 3 w1 from evalPen8_mkFastRevDataN2 W n2 3 w1]
  dsimp only [mkFastRevDataN2]
  set q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  have hqLo : leCap4 (qHat q1 (a1, t1, u1, w1)) (qHat q1 (a, t, u, w)) :=
    qHat_antitone ⟨ha1, ht1, hu1, hw1⟩
  have hqHi : leCap4 (qHat q1 (a, t, u, w)) (qHat q1 (a0, t0, u0, w0)) :=
    qHat_antitone ⟨ha0, ht0, hu0, hw0⟩
  rw [qHatFast_eq q1 a0 t0 u0 w0, qHatFast_eq q1 a1 t1 u1 w1]
  simp only [Fin.sum_univ_five, coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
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
  set b0 := rawRateN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g 0
  set c1 := prefixMaxN2 k W.ones n2 C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g ⟨1, by decide⟩
  set mat := pairMatInt k u0v (comparisonN2 W n2 q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g
  have h0 := hd_mul (sub_le_sub_right (hrow (mat 0 0) (mat 0 1) (mat 0 2) (mat 0 3) (mat 0 4) (b0 0) A1) (c1 0)) (u0v := u0v.1.1) ha0 ha1
  have h1 := hd_mul (sub_le_sub_right (hrow (mat 1 0) (mat 1 1) (mat 1 2) (mat 1 3) (mat 1 4) (b0 1) A1) (c1 1)) (u0v := u0v.1.2.1) ht0 ht1
  have h2 := hd_mul (sub_le_sub_right (hrow (mat 2 0) (mat 2 1) (mat 2 2) (mat 2 3) (mat 2 4) (b0 2) A1) (c1 2)) (u0v := u0v.1.2.2.1) hu0 hu1
  have h3 := hd_mul (sub_le_sub_right (hrow (mat 3 0) (mat 3 1) (mat 3 2) (mat 3 3) (mat 3 4) (b0 3) A1) (c1 3)) (u0v := u0v.1.2.2.2) hw0 hw1
  have h4 := max_zero_mul_le_iposMul (sub_le_sub_right (hrow (mat 4 0) (mat 4 1) (mat 4 2) (mat 4 3) (mat 4 4) (b0 4) A1) (c1 4)) u0v.2
  have htermZ : (termExcessNatN2 W n2 (a, t, u, w) : ℤ) ≤ (termExcessNatN2 W n2 (a1, t1, u1, w1) : ℤ) := by
    exact_mod_cast hterm
  have hpenZ : ((penCoordN2 W n2 0 a1 + penCoordN2 W n2 1 t1 + penCoordN2 W n2 2 u1 + penCoordN2 W n2 3 w1 : ℕ) : ℤ) ≤
      (penCoordN2 W n2 0 a : ℤ) + (penCoordN2 W n2 1 t : ℤ) + (penCoordN2 W n2 2 u : ℤ) + (penCoordN2 W n2 3 w : ℤ) := by
    push_cast; omega
  linarith

/-- Intersect coordinate intervals with the cap chamber before evaluating the box price. -/
def boxChamber (D : FastRevData) (a0 a1 t0 t1 u0 u1 w0 w1 : ℕ) : ℤ :=
  let tl := max t0 (max u0 (w0 - u1))
  let th := min t1 (min a1 w1)
  let ul := max u0 (w0 - th)
  let uh := min u1 (min th (w1 / 2))
  let wl := max w0 (max tl (2 * ul))
  let wh := min w1 (th + uh)
  boxUpper D (max a0 tl) a1 tl th ul uh wl wh

lemma reverseExprN2_le_boxChamber (W : WindowCert) (n2 : ℕ) {a0 a1 t0 t1 u0 u1 w0 w1 a t u w : ℕ}
    (hc : Chamber4 (a, t, u, w))
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (hw0 : w0 ≤ w) (hw1 : w ≤ w1) :
    reverseExprN2 W n2 (a, t, u, w) ≤ boxChamber (mkFastRevDataN2 W n2) a0 a1 t0 t1 u0 u1 w0 w1 := by
  unfold Chamber4 at hc
  dsimp only at hc
  have htl : max t0 (max u0 (w0 - u1)) ≤ t := by omega
  have hth : t ≤ min t1 (min a1 w1) := by omega
  have hul : max u0 (w0 - min t1 (min a1 w1)) ≤ u := by omega
  have huh : u ≤ min u1 (min (min t1 (min a1 w1)) (w1 / 2)) := by omega
  unfold boxChamber
  exact reverseExprN2_le_boxUpper W n2 (by omega) ha1 htl hth hul huh (by omega) (by omega)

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

lemma checkBoxFuel_sound {W : WindowCert} {n2 : ℕ} {budget : ℤ} :
    ∀ {fuel a0 a1 t0 t1 u0 u1 w0 w1 : ℕ} {Xstar : Cap4},
      checkBoxFuel (mkFastRevDataN2 W n2) budget fuel a0 a1 t0 t1 u0 u1 w0 w1 = true →
      Chamber4 Xstar →
      a0 ≤ Xstar.1 → Xstar.1 ≤ a1 →
      t0 ≤ Xstar.2.1 → Xstar.2.1 ≤ t1 →
      u0 ≤ Xstar.2.2.1 → Xstar.2.2.1 ≤ u1 →
      w0 ≤ Xstar.2.2.2 → Xstar.2.2.2 ≤ w1 →
      reverseExprN2 W n2 Xstar ≤ budget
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
    exact (reverseExprN2_le_boxChamber W n2 hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1).trans hc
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
    by_cases hbox : boxChamber (mkFastRevDataN2 W n2) a0 a1 t0 t1 u0 u1 w0 w1 ≤ budget
    · exact (reverseExprN2_le_boxChamber W n2 hch ha0 ha1 ht0 ht1 hu0 hu1 hw0 hw1).trans hbox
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

private lemma mkFastRevDataN2_u1d (W : WindowCert) (n2 : ℕ) :
    (mkFastRevDataN2 W n2).u1d = (curOfOnes W.ones ⟨1, by decide⟩).1.1 := rfl
private lemma mkFastRevDataN2_u1t (W : WindowCert) (n2 : ℕ) :
    (mkFastRevDataN2 W n2).u1t = (curOfOnes W.ones ⟨1, by decide⟩).1.2.1 := rfl
private lemma mkFastRevDataN2_u1u (W : WindowCert) (n2 : ℕ) :
    (mkFastRevDataN2 W n2).u1u = (curOfOnes W.ones ⟨1, by decide⟩).1.2.2.1 := rfl
private lemma mkFastRevDataN2_u1w (W : WindowCert) (n2 : ℕ) :
    (mkFastRevDataN2 W n2).u1w = (curOfOnes W.ones ⟨1, by decide⟩).1.2.2.2 := rfl

theorem reverse_check_cut_n2 {W : WindowCert} {n2 : ℕ} {D0 D1 : FastRevData} {budget : ℤ}
    (hD0 : mkFastRevDataN2 { W with tight := false } n2 = D0)
    (hD1 : mkFastRevDataN2 { W with tight := true } n2 = D1)
    (hl : checkBoxFuel D0 budget 23 (6 * n2) D0.u1d n2 D0.u1t n2 (cutLevel W - 1) (2 * n2) D0.u1w = true)
    (hu : checkBoxFuel D1 budget 23 (6 * n2) D1.u1d n2 D1.u1t (max n2 (cutLevel W)) D1.u1u (2 * n2) D1.u1w = true)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt W Xstar) n2 Xstar ≤ budget := by
  by_cases ht : cutLevel W ≤ Xstar.2.2.1
  · rw [priceAt, decide_eq_true ht]
    exact checkBoxFuel_sound (W := { W with tight := true }) (n2 := n2) (hD1 ▸ hu) hch
      hlb.1 (by rw [mkFastRevDataN2_u1d]; exact hle.1)
      hlb.2.1 (by rw [mkFastRevDataN2_u1t]; exact hle.2.1)
      (max_le hlb.2.2.1 ht) (by rw [mkFastRevDataN2_u1u]; exact hle.2.2.1)
      hlb.2.2.2 (by rw [mkFastRevDataN2_u1w]; exact hle.2.2.2)
  · rw [priceAt, decide_eq_false ht]
    exact checkBoxFuel_sound (W := { W with tight := false }) (n2 := n2) (hD0 ▸ hl) hch
      hlb.1 (by rw [mkFastRevDataN2_u1d]; exact hle.1)
      hlb.2.1 (by rw [mkFastRevDataN2_u1t]; exact hle.2.1)
      hlb.2.2.1 (by omega)
      hlb.2.2.2 (by rw [mkFastRevDataN2_u1w]; exact hle.2.2.2)

theorem reverse_check_hi_only_n2 {W : WindowCert} {n2 : ℕ} {D1 : FastRevData} {budget : ℤ}
    (hn2 : cutLevel W ≤ n2)
    (hD1 : mkFastRevDataN2 { W with tight := true } n2 = D1)
    (hu : checkBoxFuel D1 budget 23 (6 * n2) D1.u1d n2 D1.u1t (max n2 (cutLevel W)) D1.u1u (2 * n2) D1.u1w = true)
    {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes W.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt W Xstar) n2 Xstar ≤ budget := by
  have ht : cutLevel W ≤ Xstar.2.2.1 := le_trans hn2 hlb.2.2.1
  rw [priceAt, decide_eq_true ht]
  exact checkBoxFuel_sound (W := { W with tight := true }) (n2 := n2) (hD1 ▸ hu) hch
    hlb.1 (by rw [mkFastRevDataN2_u1d]; exact hle.1)
    hlb.2.1 (by rw [mkFastRevDataN2_u1t]; exact hle.2.1)
    (max_le hlb.2.2.1 ht) (by rw [mkFastRevDataN2_u1u]; exact hle.2.2.1)
    hlb.2.2.2 (by rw [mkFastRevDataN2_u1w]; exact hle.2.2.2)

/-! ### 4. Complete Computable Window Guards (`reverseGuardsBool`) -/

/-- Stage-1..9 `pairGuardsBool` checks for a given Tier-B2 survivor count `n2`. -/
def stageGuardsN2 (W : WindowCert) (n2 : ℕ) : Bool :=
  let k := b7000 + W.hi
  let C0 := cap4OfRow W.h0.D W.h0.w W.h0.t W.h0.u
  let C1 := cap4OfRow W.h1.D W.h1.w W.h1.t W.h1.u
  let cur := curOfOnes W.ones
  let q1 := cap4OfRow (W.ones 1).D (W.ones 1).w (W.ones 1).t (W.ones 1).u
  let A1 := (W.ones 1).A
  pairGuardsBool k (cur 0) (comparisonN2 { W with tight := false } n2 q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur 0) (comparisonN2 { W with tight := true } n2 q1, A1) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨1, by decide⟩) (stagePartnerN2 W.ones n2 ⟨2, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨2, by decide⟩) (stagePartnerN2 W.ones n2 ⟨3, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨3, by decide⟩) (stagePartnerN2 W.ones n2 ⟨4, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨4, by decide⟩) (stagePartnerN2 W.ones n2 ⟨5, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨5, by decide⟩) (stagePartnerN2 W.ones n2 ⟨6, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨6, by decide⟩) (stagePartnerN2 W.ones n2 ⟨7, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨7, by decide⟩) (stagePartnerN2 W.ones n2 ⟨8, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k (cur ⟨8, by decide⟩) (stagePartnerN2 W.ones n2 ⟨9, by decide⟩) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g

/-- Check `stageGuardsN2 W n2` for all `0 ≤ n2 ≤ m`. -/
def checkGuardsN2 (W : WindowCert) : ℕ → Bool
  | 0 => stageGuardsN2 W 0
  | m + 1 => stageGuardsN2 W (m + 1) && checkGuardsN2 W m

lemma stageGuardsN2_of_checkGuardsN2 {W : WindowCert} :
    ∀ {m n2 : ℕ}, checkGuardsN2 W m = true → n2 ≤ m → stageGuardsN2 W n2 = true
  | 0, n2, hc, hle => by
    have h0 : n2 = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; exact hc
  | m + 1, n2, hc, hle => by
    simp only [checkGuardsN2, Bool.and_eq_true] at hc
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact stageGuardsN2_of_checkGuardsN2 hc.2 (Nat.le_of_lt_succ hlt)
    · exact hc.1

/-- Exact computable guard check for a 10-row 4-cap window (row chamber/g-checks, Stage-2 slope
fallback guard, `Anchor25Q` row-8/row-9 bounds, and `pairGuardsBool` on all `n2 ≤ maxN2 W` stages 1..9 + 3 tiers). -/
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
  decide (976 ≤ W.lo ∧ W.hi ≤ 3539 ∧ (W.hi ≤ 2600 ∨ 2601 ≤ W.lo)) &&
  decide (r8.D / 9 ≤ dMax ∧ r8.w / 9 ≤ wMax ∧ r8.u / 9 ≤ uMax ∧ r9.A / 2 ≤ 398 ∧
    (W8 - 1) / 9 ≤ hMax ∧ u9.2 ≤ 398) &&
  -- `pairGuardsBool` on stages 1..9 for every feasible `n2 ≤ maxN2 W`:
  checkGuardsN2 W (maxN2 W) &&
  -- `pairGuardsBool` on all 3 terminal tiers (`Tier A`, `Tier B1`, `Tier B2`):
  pairGuardsBool k u9 (tierPartnerCap (tierABank W) u9) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
  pairGuardsBool k tierB1Max (tierPartnerCap (tierB1Bank W) tierB1Max) C0 W.h0.A W.h0.g C1 W.h1.A W.h1.g &&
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
      ∀ {n2 : ℕ} {Xstar : Cap4}, n2 ≤ maxN2 V → Chamber4 Xstar →
        leCap4 (x9Lb n2) Xstar →
        leCap4 Xstar (curOfOnes V.ones ⟨1, by decide⟩).1 →
        reverseExprN2 (priceAt V Xstar) n2 Xstar ≤ (limit : ℤ)

end Koala7014.ReverseCheck
