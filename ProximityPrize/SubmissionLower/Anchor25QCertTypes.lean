import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Mathlib-Free Computational Core for 70.44 Adaptive 1-Pole Quotient Certificates

Contains the pure Lean 4 (`Init`-only, zero Mathlib imports) definitions of `BTree`,
`buildWUTables`, `statsWU`, the 92-bank pool, tier caps, and `checkProfileCanon` +
`checkProfileCanon_of_cache`. The bank and leaf modules use only this core
and other pure Lean certificates to bound kernel replay memory.
-/

namespace Koala7000.Anchor25QCert

/-! ### 1. Exact Constants, 35-Bank Pool, Tier Caps, and Pure-`Nat` Support Stats -/

def T7014 : Nat := 179002
def n7014 : Nat := 262144
def b7014 : Nat := 131071
def p7014 : Nat := 2130706433
def aMax7014 : Nat := 490

def mLoLo : Nat := 151
def mHiLo : Nat := 2600
def hMaxLo : Nat := 6000000

def mLoHi : Nat := 2601
def mHiHi : Nat := 3429
def hMaxHi : Nat := 6950000

def SMAX : Nat := 1024

-- Compatibility aliases for shared KoalaBear field/code constants
def b7000 : Nat := 131071
def p7000 : Nat := 2130706433
def n7000 : Nat := 262144

structure BankSpec where
  D : Nat
  w : Nat
  u : Nat
  A : Nat
  /-- Local pole depth, checked against the sum of degree and width. -/
  L : Nat
  deriving DecidableEq

def NUM_BANKS : Nat := 92

/-- Compact 92-bank pool (35 distinct `(w, u)` pairs) covering all 441 LO + 672 HI profiles. -/
def getBank (idx : Nat) : BankSpec :=
  match idx with
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | 1 => ⟨269, 73, 36, 2350000, 2342⟩
  | 2 => ⟨259, 70, 34, 2350000, 2329⟩
  | 3 => ⟨191, 55, 25, 2350000, 2246⟩
  | 4 => ⟨259, 74, 36, 2350000, 2333⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | 6 => ⟨269, 77, 38, 2350000, 2346⟩
  | 7 => ⟨217, 68, 31, 2350000, 2285⟩
  | 8 => ⟨360, 99, 47, 2350000, 2059⟩
  | 9 => ⟨299, 85, 40, 2350000, 2384⟩
  | 10 => ⟨300, 92, 43, 2350000, 2947⟩
  | 11 => ⟨303, 118, 57, 2350000, 2021⟩
  | 12 => ⟨275, 118, 57, 2350000, 1993⟩
  | 13 => ⟨217, 80, 36, 2350000, 2297⟩
  | 14 => ⟨274, 79, 36, 2350000, 2353⟩
  | 15 => ⟨223, 65, 29, 2350000, 2288⟩
  | 16 => ⟨191, 60, 27, 2350000, 2251⟩
  | 17 => ⟨239, 69, 31, 2350000, 2308⟩
  | 18 => ⟨191, 66, 30, 2350000, 2257⟩
  | 19 => ⟨267, 84, 38, 2350000, 2351⟩
  | 20 => ⟨223, 83, 38, 2350000, 2306⟩
  | 21 => ⟨383, 116, 54, 2350000, 1599⟩
  | 22 => ⟨377, 112, 54, 2350000, 2089⟩
  | 23 => ⟨306, 99, 47, 2350000, 2405⟩
  | 24 => ⟨309, 101, 48, 2350000, 2410⟩
  | 25 => ⟨239, 88, 40, 2350000, 2327⟩
  | 26 => ⟨259, 96, 47, 2350000, 2355⟩
  | 27 => ⟨373, 116, 58, 2350000, 1589⟩
  | 28 => ⟨383, 120, 56, 2350000, 1603⟩
  | 29 => ⟨289, 100, 48, 2350000, 2389⟩
  | 30 => ⟨378, 116, 56, 2350000, 1594⟩
  | 31 => ⟨383, 120, 58, 2350000, 1603⟩
  | 32 => ⟨373, 122, 58, 2350000, 1595⟩
  | 33 => ⟨360, 118, 57, 2350000, 2078⟩
  | 34 => ⟨259, 101, 48, 2350000, 2360⟩
  | 35 => ⟨383, 122, 56, 2350000, 1605⟩
  | 36 => ⟨305, 100, 47, 2350000, 1500⟩
  | 37 => ⟨324, 118, 57, 2350000, 2042⟩
  | 38 => ⟨324, 112, 54, 2350000, 2036⟩
  | 39 => ⟨217, 63, 28, 2350000, 2280⟩
  | 40 => ⟨255, 74, 34, 2350000, 2329⟩
  | 41 => ⟨336, 97, 44, 2350000, 2433⟩
  | 42 => ⟨355, 103, 47, 2350000, 2458⟩
  | 43 => ⟨346, 104, 50, 2350000, 2050⟩
  | 44 => ⟨355, 112, 51, 2350000, 2467⟩
  | 45 => ⟨373, 116, 54, 2350000, 1589⟩
  | 46 => ⟨377, 118, 57, 2350000, 2095⟩
  | 47 => ⟨346, 112, 54, 2350000, 2058⟩
  | 48 => ⟨355, 122, 55, 2350000, 2477⟩
  | 49 => ⟨320, 118, 54, 2350000, 2438⟩
  | 50 => ⟨383, 122, 58, 2350000, 1605⟩
  | 51 => ⟨300, 93, 43, 2350000, 1500⟩
  | 52 => ⟨383, 116, 58, 2350000, 1599⟩
  | 53 => ⟨334, 118, 57, 2350000, 2052⟩
  | 54 => ⟨274, 91, 43, 2350000, 1715⟩
  | 55 => ⟨210, 71, 31, 2350000, 881⟩
  | 56 => ⟨180, 58, 25, 2350000, 838⟩
  | 57 => ⟨259, 90, 44, 2350000, 2349⟩
  | 58 => ⟨274, 91, 42, 2350000, 965⟩
  | 59 => ⟨334, 112, 54, 2350000, 2046⟩
  | 60 => ⟨274, 91, 43, 2350000, 2365⟩
  | 61 => ⟨336, 122, 55, 2350000, 2458⟩
  | 62 => ⟨346, 92, 44, 2350000, 2038⟩
  | 63 => ⟨366, 135, 62, 2350000, 2501⟩
  | 64 => ⟨430, 123, 60, 2350000, 2553⟩
  | 65 => ⟨377, 104, 50, 2350000, 2081⟩
  | 66 => ⟨466, 142, 69, 2350000, 1708⟩
  | 67 => ⟨466, 148, 70, 2350000, 1714⟩
  | 68 => ⟨440, 143, 70, 2350000, 2583⟩
  | 69 => ⟨360, 128, 62, 2350000, 2088⟩
  | 70 => ⟨421, 122, 56, 2350000, 2543⟩
  | 71 => ⟨466, 142, 71, 2350000, 1113⟩
  | 72 => ⟨299, 81, 38, 2350000, 2380⟩
  | 73 => ⟨466, 144, 70, 2350000, 1710⟩
  | 74 => ⟨272, 101, 46, 2350000, 2373⟩
  | 75 => ⟨387, 122, 56, 2350000, 2509⟩
  | 76 => ⟨360, 122, 59, 2350000, 2082⟩
  | 77 => ⟨306, 89, 40, 2350000, 2395⟩
  | 78 => ⟨239, 82, 37, 2350000, 2321⟩
  | 79 => ⟨255, 91, 41, 2350000, 2346⟩
  | 80 => ⟨269, 81, 40, 2350000, 2350⟩
  | 81 => ⟨269, 87, 43, 2350000, 2356⟩
  | 82 => ⟨269, 81, 38, 2350000, 2350⟩
  | 83 => ⟨259, 84, 41, 2350000, 2343⟩
  | 84 => ⟨255, 80, 36, 2350000, 2335⟩
  | 85 => ⟨239, 75, 34, 2350000, 2314⟩
  | 86 => ⟨217, 75, 34, 2350000, 2292⟩
  | 87 => ⟨490, 148, 72, 2350000, 2638⟩
  | 88 => ⟨530, 166, 81, 2350000, 1796⟩
  | 89 => ⟨530, 166, 83, 2350000, 1796⟩
  | 90 => ⟨515, 166, 81, 2350000, 1506⟩
  | _ => ⟨520, 166, 79, 2350000, 1786⟩

/-- Exact LO tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)`. -/
def tierBankLo (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (535, 163, 74, 8500000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 5 then (440, 145, 69, 6500000)
  else if r = 2 ∧ h = 1 ∧ d = 6 then (470, 163, 75, 6500000)
  else if r = 2 ∧ h = 1 ∧ d = 7 then (545, 189, 90, 9500000)
  else if 5 ≤ d ∧ d ≤ 11 ∧ h = 1 ∧ 2 ≤ r ∧ r ≤ 3 then (355, 122, 55, 6500000)
  else (383, 122, 58, 2350000)

/-- Exact HI tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)`. -/
def tierBankHi (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (770, 217, 103, 9300000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 5 then (571, 177, 83, 6900000)
  else if r = 2 ∧ h = 1 ∧ d = 6 then (633, 213, 99, 8100000)
  else if r = 2 ∧ h = 1 ∧ d = 7 then (754, 262, 119, 11800000)
  else if 5 ≤ d ∧ d ≤ 11 ∧ h = 1 ∧ 2 ≤ r ∧ r ≤ 3 then (490, 165, 78, 7100000)
  else if r = 4 ∧ ((h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12)) then (530, 166, 83, 2350000)
  else (466, 148, 74, 2350000)

/-- The bounded parameter λ allows the unused pole budget mHi - m.
For r = 2 it reaches b*d + mHi - 2. For r ≥ 3 use the unshifted lower bound. -/
def lamStartExact (d r _mLo mHi : Nat) : Nat :=
  if r = 2 then b7014 * d + mHi - 2
  else b7014 * d - (r + (r - 3) * mHi)

/-! ### 4. Multi-Bank Interval Checker (Supporting Line + Index-2 Bonus `1` and `2`) -/

structure AQInterval where
  bankIdx : Nat
  s : Nat
  c : Nat
  lo : Nat
  hi : Nat
  b0 : Nat
  b1 : Nat
  bonusMode : Nat

def AQInterval.directPole (iv : AQInterval) : Bool := iv.bonusMode == 3

def AQInterval.mode (iv : AQInterval) : Nat := if iv.directPole then 0 else iv.bonusMode

def anchorPoleIntercept (directPole : Bool) (mHi d r : Nat) (W x : Int) : Int :=
  if directPole then W - b7014 * d + r else W - x + 3 * (mHi : Int)

def anchorPoleFee (directPole : Bool) (fee1 fee2 yJ : Int) : Int :=
  max 0 (max fee1 (if directPole then yJ else fee2))

/-- Closed-form cofactor negative-length deficit sum for arbitrary bank `L_bk` and lower overhead `mLo`. -/
def cofactorLossSum (L_bk mLo D2 w2 u2 d r W x : Nat) : Int :=
  let step : Int := b7014 + mLo
  let delta : Int := step * (D2 : Int) + (x : Int) - (W : Int) + ((d + r : Int) - L_bk) * mLo
  if delta ≤ 0 then 0
  else
    let t : Int := min ((D2 : Int) + 1) ((delta + step - 1) / step)
    let z : Nat := nmin u2 (w2 / 2)
    (delta * t - step * t * (t - 1) / 2) * ((w2 + 1 - z : Nat) : Int) * ((z + 1 : Nat) : Int)

/-- Evaluate `f_a(v) = (bk.A + 1) * rank(dep) - (bk.A + 1 - a) * rank(dep - v)`. -/
def evalFv (yB yT pB pT : BTree Nat) (D_bk w_bk A_bk D2 w2 s c a v : Nat) : Int :=
  let dep := s - c * v
  let cy : Int := rankFromTables yB yT D_bk w_bk dep
  let cp : Int := rankFromTables pB pT D2 w2 (dep - v)
  ((A_bk + 1 : Nat) : Int) * cy - (((A_bk + 1 : Nat) : Int) - (a : Int)) * cp

/-- Supporting-line maxima `(mc, top)` for `bonusMode = 0`. -/
def evalMaxPair (yB yT pB pT : BTree Nat) (D_bk w_bk A_bk D2 w2 d r s c a beta : Nat) : Int × Int :=
  let rec loopV : Nat → Int → Int → Int × Int
    | 0, mc, top => (mc, top)
    | v + 1, mc, top =>
      let fv := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a v
      let mc' := if mc < fv then fv else mc
      let tv := fv - (beta : Int) * (v : Int)
      let top' := if top < tv then tv else top
      loopV v mc' top'
  loopV (d + r + 1) 0 0

/-- Index-2 `i = 1` bonus parameters `(mc, eta)` for `bonusMode = 1`. -/
def evalBonus1 (yB yT pB pT : BTree Nat) (D_bk w_bk A_bk D2 w2 d r s c a : Nat) : Int × Int :=
  let (mc, _) := evalMaxPair yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0
  let fv0 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 0
  let fv1 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 1
  let fv2 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 2
  let eta := max 0 (min ((mc - fv0) / 2) (min ((mc - fv1) / 2) (mc - fv2)))
  (mc, eta)

/-- Index-2 `i = 2` bonus parameters `(mc, etaA, etaF)` for `bonusMode = 2`. -/
def evalBonus2 (yB yT pB pT : BTree Nat) (D_bk w_bk A_bk D2 w2 d r s c a : Nat) : Int × Int × Int :=
  let (mc, _) := evalMaxPair yB yT pB pT D_bk w_bk A_bk D2 w2 d r s c a 0
  let fv0 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 0
  let fv1 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 1
  let fv2 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 2
  let fv3 := evalFv yB yT pB pT D_bk w_bk A_bk D2 w2 s c a 3
  let etaA := max 0 (min ((mc - fv0) / 3) (min ((mc - fv1) / 3) (min ((mc - fv2) / 2) (mc - fv3))))
  let etaF := max 0 (min ((mc - fv0) / 2) (min ((mc - fv1) / 2) (min ((mc - fv2) / 2) (mc - fv3))))
  (mc, etaA, etaF)

/-- Ordinary codimension upper bound `mcost(x)` for `bonusMode ∈ {0, 1, 2}`. -/
def evalMcost (mLo bonusMode beta : Nat) (p1 p2 p3 : Int) (x : Nat) : Int :=
  match bonusMode with
  | 0 => ((n7014 - T7014 : Nat) : Int) * p1 + (T7014 : Int) * p2 + (x : Int) * (beta : Int)
  | 1 => (n7014 : Int) * p1 + p2 * (max (0 : Int) ((x : Int) - b7014 + 2) - ((n7014 + T7014 : Nat) : Int))
  | _ =>
    let adjA := p2 * (max (0 : Int) ((x : Int) - b7014 + 2) - ((n7014 + 2 * T7014 : Nat) : Int))
    let adjF := p3 * (max (0 : Int) ((x : Int) - 3 * b7014 + 2 - (mLo : Int)) - ((2 * T7014 : Nat) : Int))
    (n7014 : Int) * p1 + max adjA adjF

def evalEndpointDelta (bk : BankSpec) (mLo mHi : Nat) (yR yN yI0 pR pN pI0 fee : Int)
    (D2 w2 u2 d r s c a bonusMode beta : Nat) (p1 p2 p3 : Int) (x : Nat) (directPole : Bool := false) : Int :=
  let W : Nat := s * T7014 - c * x
  let L_bk : Nat := bk.L
  let pc : Int := ((bk.A + 1 : Nat) : Int) - (a : Int)
  let loss : Int := cofactorLossSum L_bk mLo D2 w2 u2 d r W x
  let mcost : Int := evalMcost mLo bonusMode beta p1 p2 p3 x
  ((bk.A + 1 : Nat) : Int) * ((W : Int) * yR - b7014 * yN + yI0) -
    pc * (pR * anchorPoleIntercept directPole mHi d r W x - b7014 * pN + pI0 + loss) -
    mcost - (mHi : Int) * fee

def checkIntervalCore (mLo mHi hMax : Nat) (allowBonus : Bool) (D_t w_t u_t A_t : Nat)
    (yTbl pTbl : Nat → BTree Nat × BTree Nat) (ySt pSt : Nat → Nat × Nat × Nat × Nat)
    (d r h expectedLo : Nat) (iv : AQInterval) : Bool :=
  if !Nat.ble (iv.bankIdx + 1) NUM_BANKS then false
  else
    let bk := getBank iv.bankIdx
    let L_bk := bk.L
    let D2 := bk.D - d
    let w2 := bk.w - r
    let u2 := bk.u - h
    let tierOk :=
      Nat.ble bk.D D_t && Nat.ble bk.w w_t && Nat.ble bk.u u_t && Nat.ble bk.A A_t &&
      Nat.ble d bk.D && Nat.ble r bk.w && Nat.ble h bk.u &&
      Nat.ble bk.w bk.D && Nat.ble w2 D2 && Nat.ble aMax7014 bk.A && Nat.ble (bk.D + bk.w) bk.L
    let bonusOk :=
      match iv.bonusMode with
      | 0 => true
      | 1 => allowBonus && (r == 2) && (h == 1) && Nat.ble d 4 && (iv.b0 == 0) && (iv.b1 == 0)
      | 2 => allowBonus && (r == 2) && (h == 1) && ((d == 4) || (d == 5)) && (iv.b0 == 0) && (iv.b1 == 0)
      | 3 => (r == 4) && ((d == 11) || (d == 12)) && ((h == 1) || (h == 2))
      | _ => false
    let wOk :=
      Nat.ble iv.s (SMAX - 1) &&
      (iv.lo == expectedLo) &&
      Nat.ble iv.lo iv.hi &&
      Nat.ble (iv.c * iv.hi + 1) (iv.s * T7014) &&
      Nat.ble ((iv.s * T7014 - iv.c * iv.lo) + L_bk * mHi + hMax + 1) p7014
    if !(tierOk && bonusOk && wOk) then false
    else
      let (yB, yT) := yTbl iv.bankIdx
      let (pB, pT) := pTbl iv.bankIdx
      let (yR, yN, yI0, yJ) := ySt iv.bankIdx
      let (pR, pN, pI0, _) := pSt iv.bankIdx
      let fee1 : Int := (bk.D : Int) * ((L_bk : Int) * yR - yN) -
        (D2 : Int) * (((L_bk - (d + r) : Nat) : Int) * pR - pN)
      let fee2 : Int := (yJ : Int) - ((bk.A + 1 - aMax7014 : Nat) : Int) * pR
      let fee : Int := anchorPoleFee iv.directPole fee1 fee2 yJ
      let (a1p1, a1p2, a1p3) : Int × Int × Int :=
        match iv.mode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
      let (a2p1, a2p2, a2p3) : Int × Int × Int :=
        match iv.mode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
      let d1Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.mode iv.b0 a1p1 a1p2 a1p3 iv.lo iv.directPole
      let d1Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.mode iv.b0 a1p1 a1p2 a1p3 iv.hi iv.directPole
      let d2Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.mode iv.b1 a2p1 a2p2 a2p3 iv.lo iv.directPole
      let d2Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.mode iv.b1 a2p1 a2p2 a2p3 iv.hi iv.directPole
      decide (0 < d1Lo) && decide (0 < d1Hi) && decide (0 < d2Lo) && decide (0 < d2Hi)

def checkIntervalListCore (mLo mHi hMax : Nat) (allowBonus : Bool) (D_t w_t u_t A_t : Nat)
    (yTbl pTbl : Nat → BTree Nat × BTree Nat) (ySt pSt : Nat → Nat × Nat × Nat × Nat)
    (d r h : Nat) : Nat → List AQInterval → Bool
  | expectedLo, [] => expectedLo == hMax + 1
  | expectedLo, iv :: rest =>
    checkIntervalCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h expectedLo iv &&
    checkIntervalListCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl pTbl ySt pSt d r h (iv.hi + 1) rest

/-- Canonical (uncached) interval list check for a profile `(d, r, h)`. -/
def checkProfileCanon (isHi : Bool) (d r h : Nat) (ivs : List AQInterval) : Bool :=
  let mLo := if isHi then mLoHi else mLoLo
  let mHi := if isHi then mHiHi else mHiLo
  let hMax := if isHi then hMaxHi else hMaxLo
  let (D_t, w_t, u_t, A_t) := if isHi then tierBankHi d r h else tierBankLo d r h
  checkIntervalListCore mLo mHi hMax true D_t w_t u_t A_t
    (fun i => let bk := getBank i; buildWUTables bk.w bk.u)
    (fun i => let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (fun i => let bk := getBank i; statsWU bk.D bk.w bk.u)
    (fun i => let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    d r h (lamStartExact d r mLo mHi) ivs

/-- Compositional cache bridge: if cached tables/stats agree on all banks used by `ivs`,
checking with fast literal tables implies `checkProfileCanon`. -/
theorem checkIntervalCore_congr {mLo mHi hMax : Nat} {allowBonus : Bool} {D_t w_t u_t A_t : Nat}
    {yTbl1 yTbl2 pTbl1 pTbl2 : Nat → BTree Nat × BTree Nat}
    {ySt1 ySt2 pSt1 pSt2 : Nat → Nat × Nat × Nat × Nat}
    {d r h expectedLo : Nat} {iv : AQInterval}
    (hyT : yTbl1 iv.bankIdx = yTbl2 iv.bankIdx)
    (hpT : pTbl1 iv.bankIdx = pTbl2 iv.bankIdx)
    (hyS : ySt1 iv.bankIdx = ySt2 iv.bankIdx)
    (hpS : pSt1 iv.bankIdx = pSt2 iv.bankIdx) :
    checkIntervalCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl1 pTbl1 ySt1 pSt1 d r h expectedLo iv =
    checkIntervalCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl2 pTbl2 ySt2 pSt2 d r h expectedLo iv := by
  unfold checkIntervalCore
  dsimp only
  rw [hyT, hpT, hyS, hpS]

theorem checkIntervalListCore_of_cache {mLo mHi hMax : Nat} {allowBonus : Bool} {D_t w_t u_t A_t : Nat}
    {yTbl1 yTbl2 pTbl1 pTbl2 : Nat → BTree Nat × BTree Nat}
    {ySt1 ySt2 pSt1 pSt2 : Nat → Nat × Nat × Nat × Nat}
    {d r h expectedLo : Nat} {ivs : List AQInterval} {mask : Nat → Bool}
    (hhyT : ∀ i < NUM_BANKS, yTbl1 i = yTbl2 i)
    (hhyS : ∀ i < NUM_BANKS, ySt1 i = ySt2 i)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl1 i = pTbl2 i)
    (hhpS : ∀ i, mask i = true → pSt1 i = pSt2 i)
    (hok : checkIntervalListCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl1 pTbl1 ySt1 pSt1 d r h expectedLo ivs = true) :
    checkIntervalListCore mLo mHi hMax allowBonus D_t w_t u_t A_t yTbl2 pTbl2 ySt2 pSt2 d r h expectedLo ivs = true := by
  induction ivs generalizing expectedLo with
  | nil => exact hok
  | cons iv rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hmask
    simp only [checkIntervalListCore, Bool.and_eq_true] at hok ⊢
    have hidx : iv.bankIdx < NUM_BANKS := by
      have h1 := hok.1
      unfold checkIntervalCore at h1
      cases hb : Nat.ble (iv.bankIdx + 1) NUM_BANKS
      · simp [hb] at h1
      · have := Nat.ble_eq.mp hb; omega
    refine ⟨?_, ih hmask.2 hok.2⟩
    rw [← checkIntervalCore_congr (hhyT iv.bankIdx hidx) (hhpT iv.bankIdx hmask.1)
      (hhyS iv.bankIdx hidx) (hhpS iv.bankIdx hmask.1)]
    exact hok.1

theorem checkProfileCanon_of_cache {isHi : Bool} {d r h : Nat} {ivs : List AQInterval}
    {yTbl pTbl : Nat → BTree Nat × BTree Nat} {ySt pSt : Nat → Nat × Nat × Nat × Nat} {mask : Nat → Bool}
    (hhyT : ∀ i < NUM_BANKS, yTbl i = let bk := getBank i; buildWUTables bk.w bk.u)
    (hhyS : ∀ i < NUM_BANKS, ySt i = let bk := getBank i; statsWU bk.D bk.w bk.u)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl i = let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (hhpS : ∀ i, mask i = true → pSt i = let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    (hok : checkIntervalListCore
      (if isHi then mLoHi else mLoLo) (if isHi then mHiHi else mHiLo) (if isHi then hMaxHi else hMaxLo)
      true
      (if isHi then tierBankHi d r h else tierBankLo d r h).1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.2
      yTbl pTbl ySt pSt d r h (lamStartExact d r (if isHi then mLoHi else mLoLo) (if isHi then mHiHi else mHiLo)) ivs = true) :
    checkProfileCanon isHi d r h ivs = true := by
  unfold checkProfileCanon
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok

end Koala7000.Anchor25QCert
