import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Mathlib-Free Computational Core for 70.29 Adaptive 1-Pole Quotient Certificates

Contains the pure Lean 4 (`Init`-only, zero Mathlib imports) definitions of `BTree`,
`buildWUTables`, `statsWU`, the 35-bank pool, tier caps, and `checkProfileCanon` +
`checkProfileCanon_of_cache`. The bank and leaf modules use only this core
and other pure Lean certificates to bound kernel replay memory.
-/

namespace Koala7000.Anchor25QCert

/-! ### 1. Exact Constants, 35-Bank Pool, Tier Caps, and Pure-`Nat` Support Stats -/

def T7014 : Nat := 179147
def n7014 : Nat := 262144
def b7014 : Nat := 131071
def p7014 : Nat := 2130706433
def aMax7014 : Nat := 398

def mLoLo : Nat := 859
def mHiLo : Nat := 2600
def hMaxLo : Nat := 3930000

def mLoHi : Nat := 2601
def mHiHi : Nat := 3747
def hMaxHi : Nat := 4550000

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

def NUM_BANKS : Nat := 41

/-- Compact 35-bank pool (35 distinct `(w, u)` pairs) covering all 441 LO + 672 HI profiles. -/
def getBank (idx : Nat) : BankSpec :=
  match idx with
  | 0 => ⟨180, 58, 25, 4000000, 838⟩
  | 1 => ⟨265, 68, 28, 2000000, 933⟩
  | 2 => ⟨210, 71, 31, 4000000, 881⟩
  | 3 => ⟨274, 78, 42, 2000000, 952⟩
  | 4 => ⟨274, 91, 42, 2000000, 965⟩
  | 5 => ⟨265, 92, 39, 4000000, 957⟩
  | 6 => ⟨360, 108, 48, 5400000, 1068⟩
  | 7 => ⟨348, 121, 54, 4000000, 1069⟩
  | 8 => ⟨284, 88, 43, 2000000, 1572⟩
  | 9 => ⟨302, 104, 49, 4000000, 1500⟩
  | 10 => ⟨299, 108, 49, 4000000, 1500⟩
  | 11 => ⟨304, 107, 49, 4000000, 1500⟩
  | 12 => ⟨305, 100, 47, 4000000, 1500⟩
  | 13 => ⟨300, 93, 43, 4000000, 1500⟩
  | 14 => ⟨299, 88, 40, 4000000, 1500⟩
  | 15 => ⟨284, 113, 49, 4000000, 1047⟩
  | 16 => ⟨350, 108, 53, 4000000, 1108⟩
  | 17 => ⟨533, 151, 67, 6500000, 1734⟩
  | 18 => ⟨444, 120, 48, 6500000, 1353⟩
  | 19 => ⟨744, 208, 92, 6500000, 1041⟩
  | 20 => ⟨716, 216, 96, 6500000, 932⟩
  | 21 => ⟨804, 264, 120, 6500000, 1068⟩
  | 22 => ⟨958, 338, 151, 9500000, 1340⟩
  | 23 => ⟨369, 110, 51, 6500000, 1979⟩
  | 24 => ⟨413, 122, 57, 6500000, 2035⟩
  | 25 => ⟨384, 120, 55, 6500000, 2004⟩
  | 26 => ⟨392, 148, 68, 6500000, 2040⟩
  | 27 => ⟨1004, 280, 134, 6500000, 2963⟩
  | 28 => ⟨520, 160, 72, 6500000, 2372⟩
  | 29 => ⟨500, 168, 82, 6500000, 2378⟩
  | 30 => ⟨370, 116, 54, 6500000, 1658⟩
  | 31 => ⟨410, 124, 61, 6500000, 734⟩
  | 32 => ⟨1056, 298, 137, 7500000, 2244⟩
  | 33 => ⟨492, 151, 74, 6500000, 643⟩
  | 34 => ⟨492, 186, 84, 6500000, 678⟩
  | 35 => ⟨538, 164, 81, 6500000, 741⟩
  | 36 => ⟨413, 123, 57, 6500000, 2035⟩
  | 37 => ⟨347, 120, 54, 6500000, 1069⟩
  | 38 => ⟨304, 107, 49, 6500000, 1500⟩
  | 39 => ⟨845, 252, 113, 6500000, 1116⟩
  | 40 => ⟨949, 312, 142, 6500000, 1261⟩
  | _ => ⟨492, 186, 84, 6500000, 678⟩

/-- Exact LO tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)`. -/
def tierBankLo (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (533, 151, 67, 6500000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 5 then (520, 168, 82, 6500000)
  else if r = 2 ∧ h = 1 ∧ d = 6 then (305, 108, 49, 4000000)
  else if r = 2 ∧ h = 1 ∧ d = 7 then (305, 108, 49, 4000000)
  else if (d = 8 ∨ d = 9) ∧ h = 1 ∧ 2 ≤ r ∧ r ≤ 3 then (299, 113, 49, 4000000)
  else (305, 100, 47, 4000000)

/-- Exact HI tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)`. -/
def tierBankHi (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (1056, 298, 137, 7500000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 5 then (845, 252, 113, 6500000)
  else if r = 2 ∧ h = 1 ∧ d = 6 then (949, 312, 142, 6500000)
  else if r = 2 ∧ h = 1 ∧ d = 7 then (958, 338, 151, 9500000)
  else if (d = 8 ∨ d = 9) ∧ h = 1 ∧ 2 ≤ r ∧ r ≤ 3 then (538, 186, 84, 6500000)
  else (413, 124, 61, 6500000)

/-- The bounded parameter λ allows the unused pole budget mHi - m.
For r = 2 it reaches b*d + mHi - 2. For r ≥ 3 use the unshifted lower bound. -/
def lamStartExact (d r _mLo mHi : Nat) : Nat :=
  if r = 2 then b7014 * d + mHi - 2
  else b7014 * d - (r + (r - 3) * mHi)

/-- Start of the ordinary certificate list. The exceptional high d4 prefix is
verified separately with the index-2 evaluators. -/
def profileStart (isHi : Bool) (d r h : Nat) : Nat :=
  if isHi && (d == 4) && (r == 2) && (h == 1) then 652508
  else lamStartExact d r (if isHi then mLoHi else mLoLo) (if isHi then mHiHi else mHiLo)

/-! ### 4. Multi-Bank Interval Checker (Supporting Line + Index-2 Bonus `1` and `2`) -/

structure AQInterval where
  bankIdx : Nat
  s : Nat
  c : Nat
  lo : Nat
  hi : Nat
  b0 : Nat
  b1 : Nat
  /-- The low two bits select the bonus mode. The remaining bits encode a pole
  depth override, with zero selecting the enumerated bank's depth. -/
  bonusMode : Nat

def AQInterval.rawMode (iv : AQInterval) : Nat := iv.bonusMode % 4

def AQInterval.directPole (iv : AQInterval) : Bool := iv.rawMode == 3

def AQInterval.mode (iv : AQInterval) : Nat := if iv.directPole then 0 else iv.rawMode

def AQInterval.bank (iv : AQInterval) : BankSpec :=
  let bk := getBank iv.bankIdx
  let depth := iv.bonusMode / 4
  { bk with L := if depth = 0 then bk.L else depth }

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

def anchorPoleIntercept (directPole : Bool) (mHi d r : Nat) (W x : Int) : Int :=
  if directPole then W - b7014 * d + r else W - x + 3 * (mHi : Int)

def anchorPoleFee (directPole : Bool) (fee1 fee2 yJ : Int) : Int :=
  max 0 (max fee1 (if directPole then yJ else fee2))

def evalEndpointDelta (bk : BankSpec) (mLo mHi : Nat) (yR yN yI0 pR pN pI0 fee : Int)
    (D2 w2 u2 d r s c a bonusMode beta : Nat) (p1 p2 p3 : Int) (x : Nat)
    (directPole : Bool := false) : Int :=
  let W : Nat := s * T7014 - c * x
  let L_bk : Nat := bk.L
  let pc : Int := ((bk.A + 1 : Nat) : Int) - (a : Int)
  let loss : Int := cofactorLossSum L_bk mLo D2 w2 u2 d r W x
  let pBase : Int := anchorPoleIntercept directPole mHi d r W x
  let mcost : Int := evalMcost mLo bonusMode beta p1 p2 p3 x
  ((bk.A + 1 : Nat) : Int) * ((W : Int) * yR - b7014 * yN + yI0) -
    pc * (pR * pBase - b7014 * pN + pI0 + loss) -
    mcost - (mHi : Int) * fee

def checkIntervalCore (mLo mHi hMax : Nat) (allowBonus : Bool) (D_t w_t u_t A_t : Nat)
    (yTbl pTbl : Nat → BTree Nat × BTree Nat) (ySt pSt : Nat → Nat × Nat × Nat × Nat)
    (d r h expectedLo : Nat) (iv : AQInterval) : Bool :=
  if !Nat.ble (iv.bankIdx + 1) NUM_BANKS then false
  else
    let bk := iv.bank
    let L_bk := bk.L
    let D2 := bk.D - d
    let w2 := bk.w - r
    let u2 := bk.u - h
    let tierOk :=
      Nat.ble bk.D D_t && Nat.ble bk.w w_t && Nat.ble bk.u u_t && Nat.ble bk.A A_t &&
      Nat.ble d bk.D && Nat.ble r bk.w && Nat.ble h bk.u &&
      Nat.ble bk.w bk.D && Nat.ble w2 D2 && Nat.ble aMax7014 bk.A && Nat.ble (bk.D + bk.w) bk.L
    let bonusOk :=
      match iv.rawMode with
      | 0 => true
      | 1 => allowBonus && (r == 2) && (h == 1) && Nat.ble d 4 && (iv.b0 == 0) && (iv.b1 == 0)
      | 2 => allowBonus && (r == 2) && (h == 1) && ((d == 4) || (d == 5)) && (iv.b0 == 0) && (iv.b1 == 0)
      | 3 => allowBonus && (d == 7) && (r == 2) && (h == 1)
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
  checkIntervalListCore mLo mHi hMax isHi D_t w_t u_t A_t
    (fun i => let bk := getBank i; buildWUTables bk.w bk.u)
    (fun i => let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (fun i => let bk := getBank i; statsWU bk.D bk.w bk.u)
    (fun i => let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    d r h (profileStart isHi d r h) ivs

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
      isHi
      (if isHi then tierBankHi d r h else tierBankLo d r h).1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.2
      yTbl pTbl ySt pSt d r h (profileStart isHi d r h) ivs = true) :
    checkProfileCanon isHi d r h ivs = true := by
  unfold checkProfileCanon
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok

end Koala7000.Anchor25QCert
