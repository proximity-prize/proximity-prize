set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Mathlib-Free Computational Core for 70.20 Adaptive 1-Pole Quotient Certificates

Contains the pure Lean 4 (`Init`-only, zero Mathlib imports) definitions of `BTree`,
`buildWUTables`, `statsWU`, the 22-bank pool, tier caps, and `checkProfileCanon` +
`checkProfileCanon_of_cache`. The bank and leaf modules use only this core
and other pure Lean certificates to bound kernel replay memory.
-/

namespace Koala7000.Anchor25QCert

/-! ### 1. Exact Constants, 22-Bank Pool, Tier Caps, and Pure-`Nat` Support Stats -/

def T7014 : Nat := 179244
def n7014 : Nat := 262144
def b7014 : Nat := 131071
def p7014 : Nat := 2130706433
def aMax7014 : Nat := 398

def mLoLo : Nat := 1401
def mHiLo : Nat := 2600
def hMaxLo : Nat := 3930000

def mLoHi : Nat := 2601
def mHiHiLo : Nat := 3460
def mLoHiHi : Nat := 3461
def mHiHi : Nat := 3539
def hMaxHi : Nat := 4500000

def SMAX : Nat := 400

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

def NUM_BANKS : Nat := 22

/-- Compact 22-bank pool (18 distinct `(w, u)` pairs) covering all 441 LO + 667 HI + 5 HI_lo + 5 HI_hi profiles. -/
def getBank (idx : Nat) : BankSpec :=
  match idx with
  | 0 => ⟨180, 58, 25, 4000000, 838⟩
  | 1 => ⟨195, 58, 25, 4000000, 853⟩
  | 2 => ⟨210, 63, 29, 4000000, 873⟩
  | 3 => ⟨265, 68, 28, 2000000, 933⟩
  | 4 => ⟨210, 71, 31, 4000000, 881⟩
  | 5 => ⟨246, 73, 34, 2000000, 919⟩
  | 6 => ⟨274, 78, 42, 2000000, 952⟩
  | 7 => ⟨230, 80, 34, 2000000, 910⟩
  | 8 => ⟨274, 82, 42, 2000000, 956⟩
  | 9 => ⟨274, 84, 42, 2000000, 958⟩
  | 10 => ⟨242, 91, 42, 2000000, 933⟩
  | 11 => ⟨274, 91, 42, 2000000, 965⟩
  | 12 => ⟨265, 92, 39, 4000000, 957⟩
  | 13 => ⟨345, 98, 43, 4000000, 443⟩
  | 14 => ⟨349, 106, 53, 4000000, 1055⟩
  | 15 => ⟨390, 106, 53, 2000000, 1096⟩
  | 16 => ⟨360, 108, 48, 5400000, 1068⟩
  | 17 => ⟨348, 121, 54, 4000000, 1069⟩
  | 18 => ⟨370, 126, 57, 4000000, 496⟩
  | 19 => ⟨390, 106, 53, 5000000, 1096⟩
  | 20 => ⟨248, 95, 44, 2000000, 343⟩
  | _ => ⟨285, 86, 43, 2000000, 371⟩

/-- Exact LO tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)`. -/
def tierBankLo (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d ≤ 5 then (360, 108, 48, 5400000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 7 then (265, 92, 39, 4000000)
  else (210, 71, 31, 4000000)

/-- Exact HI tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)` (`2601 ≤ m ≤ 3460` and shared HI). -/
def tierBankHi (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (390, 116, 53, 2000000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 7 then (349, 122, 54, 4000000)
  else (274, 91, 42, 2000000)

/-- Exact HI_hi tier cap `(D_t, w_t, u_t, A_t)` for profile `(d, r, h)` (`3461 ≤ m ≤ 3539`). -/
def tierBankHiHi (d r h : Nat) : Nat × Nat × Nat × Nat :=
  if r = 2 ∧ h = 1 ∧ d = 4 then (390, 116, 53, 5000000)
  else if r = 2 ∧ h = 1 ∧ d ≤ 7 then (370, 126, 57, 4000000)
  else (285, 95, 44, 2000000)

/-- Exact lower bound on `λ = H - ∑ [ν_α - e_α - 2]_+` when `k = b + m` (`mLo ≤ m ≤ mHi`):
- For `r = 2`: `H ≥ (b + m)d - 2` and `poleSave ≤ m(d - 1)` give `λ ≥ b*d + mLo - 2`
  (subsuming the `d = 7` kink automatically!).
- For `r ≥ 3`: `H ≥ (b + m)d - r` and `poleSave ≤ m(d + r - 3)` give `λ ≥ b*d - r - (r - 3)*mHi`. -/
def lamStartExact (d r mLo mHi : Nat) : Nat :=
  if r = 2 then b7014 * d + mLo - 2
  else b7014 * d - (r + (r - 3) * mHi)

def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b
def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a

/-- Pure-`Nat` stats `(triCount, triDegreeSum, triIndexSum, triDegSqSum)` for `t = w`. -/
def statsWU (D w u : Nat) : Nat × Nat × Nat × Nat :=
  let rec loopI (e w : Nat) : Nat → Nat → Nat → Nat × Nat
    | 0, ac, ai => (ac, ai)
    | i + 1, ac, ai =>
      let m := nmin (e - i) (w - 2 * i)
      loopI e w i (ac + (m + 1)) (ai + (m * (m + 1) / 2 + 2 * i * (m + 1)))
  let rec loopQ : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
    | 0, ac, ad, ai, aj => (ac, ad, ai, aj)
    | q + 1, ac, ad, ai, aj =>
      let e := nmin q w
      let iMax := nmin e (nmin (w / 2) u)
      let (lc, li) := loopI e w (iMax + 1) 0 0
      loopQ q (ac + lc) (ad + q * lc) (ai + li) (aj + q * q * lc)
  loopQ (D + 1) 0 0 0 0

/-! ### 2. Balanced Binary Tree (`BTree`, Depth 9 = 512 Leaves) -/

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α
  deriving DecidableEq

def BTree.mkConst {α : Type} (v : α) : Nat → BTree α
  | 0 => .leaf v
  | d + 1 => let t := BTree.mkConst v d; .node t t

def BTree.get {α : Type} (defVal : α) : Nat → BTree α → Nat → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, idx =>
    let half := 1 <<< d
    if Nat.ble half idx then r.get defVal d (idx - half) else l.get defVal d idx
  | _, _, _ => defVal

def BTree.addAt : Nat → BTree Int → Nat → Int → BTree Int
  | 0, .leaf v, 0, δ => .leaf (v + δ)
  | d + 1, .node l r, idx, δ =>
    let half := 1 <<< d
    if Nat.ble half idx then .node l (r.addAt d (idx - half) δ) else .node (l.addAt d idx δ) r
  | _, t, _, _ => t

def BTree.ofList {α : Type} (defVal : α) : Nat → List α → BTree α
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf defVal
  | d + 1, xs =>
    let half := 1 <<< d
    let l := xs.take half
    let r := xs.drop half
    .node (BTree.ofList defVal d l) (BTree.ofList defVal d r)

def BTree.toList {α : Type} : BTree α → List α
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

/-! ### 3. Difference-Array Rank Tables (`buildWUTables`) -/

def TDEPTH : Nat := 9 -- 2^9 = 512 > SMAX = 400

def addDiff (t : BTree Int) (idx : Nat) (δ : Int) : BTree Int :=
  if Nat.ble 512 idx then t else t.addAt TDEPTH idx δ

def stride2List (xs : List Int) : List Int :=
  let rec go : List Int → Int → Int → List Int
    | [], _, _ => []
    | x :: rest, a, b =>
      let cur := a + x
      cur :: go rest b cur
  go xs 0 0

def stride3List (xs : List Int) : List Int :=
  let rec go : List Int → Int → Int → Int → List Int
    | [], _, _, _ => []
    | x :: rest, a, b, c =>
      let cur := a + x
      cur :: go rest b c cur
  go xs 0 0 0

def zipAdd (xs ys : List Int) : List Int :=
  match xs, ys with
  | x :: xr, y :: yr => (x + y) :: zipAdd xr yr
  | _, _ => []

def prefSumZ (xs : List Int) : List Int :=
  let rec go : List Int → Int → List Int
    | [], _ => []
    | x :: rest, acc =>
      let acc' := acc + x
      acc' :: go rest acc'
  go xs 0

/-- Builds `(baseTree, tailTree)` of depth 9 (`Nat` trees):
- `baseTree.get 0 9 S = ∑_{q < w} triLayerRank S q w w u` for `S < 512`,
- `tailTree.get 0 9 S = ∑_{m ≤ S} triLayerRank m w w w u` for `S < 512`. -/
def buildWUTables (w u : Nat) : BTree Nat × BTree Nat :=
  let rec loopA (q : Nat) : Nat → BTree Int → BTree Int → BTree Int × BTree Int
    | 0, h2, h3 => (h2, h3)
    | a + 1, h2, h3 =>
      let r := nmin a (nmin (w - a) u)
      let z := if Nat.ble w (q + r) then nmin (q + r - w + 1) (r + 1) else 0
      let h2' :=
        if z == 0 then h2
        else
          let t2 := q + 2 * a + 1 - w - r
          addDiff (addDiff h2 t2 1) (t2 + 2 * z) (-1)
      let h3' :=
        if Nat.ble z r then
          let t3 := 2 * (a - r) + 1
          addDiff (addDiff h3 (t3 + 3 * z) 1) (t3 + 3 * (r + 1)) (-1)
        else h3
      loopA q a h2' h3'
  let rec loopQ : Nat → BTree Int → BTree Int → BTree Int × BTree Int
    | 0, h2, h3 => (h2, h3)
    | q + 1, h2, h3 =>
      let (h2', h3') := loopA q (q + 1) h2 h3
      loopQ q h2' h3'
  let emptyT := BTree.mkConst (0 : Int) TDEPTH
  let (bh2, bh3) := loopQ w emptyT emptyT
  let baseRaw := zipAdd (stride2List bh2.toList) (stride3List bh3.toList)
  let baseN := (prefSumZ (prefSumZ baseRaw)).map Int.toNat
  let rec loopTail : Nat → BTree Int → BTree Int
    | 0, th2 => th2
    | a + 1, th2 =>
      let r := nmin a (nmin (w - a) u)
      let t2 := 2 * a + 1 - r
      loopTail a (addDiff (addDiff th2 t2 1) (t2 + 2 * (r + 1)) (-1))
  let th2 := loopTail (w + 1) emptyT
  let tailRaw := stride2List th2.toList
  let tailN := (prefSumZ (prefSumZ (prefSumZ tailRaw))).map Int.toNat
  (BTree.ofList 0 TDEPTH baseN, BTree.ofList 0 TDEPTH tailN)

/-- Process the top `count` layers of the difference arrays before checking the rest.
Factoring the largest rank tables this way bounds peak kernel memory. -/
def upperLayers (w u cut : Nat) : Nat → BTree Int → BTree Int → BTree Int × BTree Int
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    let ab := buildWUTables.loopA w u (cut + n) (cut + n + 1) a b
    upperLayers w u cut n ab.1 ab.2

theorem loopQ_split (w u cut count : Nat) (a b : BTree Int) :
    buildWUTables.loopQ w u (cut + count) a b =
      let ab := upperLayers w u cut count a b
      buildWUTables.loopQ w u cut ab.1 ab.2 := by
  induction count generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, buildWUTables.loopQ, upperLayers]
    exact ih _ _

def rankFromTables (baseT tailT : BTree Nat) (D w S : Nat) : Nat :=
  let span := D + 1 - w
  let bVal := baseT.get 0 TDEPTH S
  let tVal := tailT.get 0 TDEPTH S
  let subVal := if Nat.ble span S then tailT.get 0 TDEPTH (S - span) else 0
  bVal + tVal - subVal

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
    (D2 w2 u2 d r s c a bonusMode beta : Nat) (p1 p2 p3 : Int) (x : Nat) : Int :=
  let W : Nat := s * T7014 - c * x
  let L_bk : Nat := bk.L
  let pc : Int := ((bk.A + 1 : Nat) : Int) - (a : Int)
  let loss : Int := cofactorLossSum L_bk mLo D2 w2 u2 d r W x
  let mcost : Int := evalMcost mLo bonusMode beta p1 p2 p3 x
  ((bk.A + 1 : Nat) : Int) * ((W : Int) * yR - b7014 * yN + yI0) -
    pc * (pR * ((W : Int) - x + 3 * (mHi : Int)) - b7014 * pN + pI0 + loss) -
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
      let fee : Int := max 0 (max fee1 fee2)
      let (a1p1, a1p2, a1p3) : Int × Int × Int :=
        match iv.bonusMode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1 iv.b0; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c 1
      let (a2p1, a2p2, a2p3) : Int × Int × Int :=
        match iv.bonusMode with
        | 0 => let (m, t) := evalMaxPair yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014 iv.b1; (m, t, 0)
        | 1 => let (m, e) := evalBonus1 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014; (m, e, 0)
        | _ => evalBonus2 yB yT pB pT bk.D bk.w bk.A D2 w2 d r iv.s iv.c aMax7014
      let d1Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.bonusMode iv.b0 a1p1 a1p2 a1p3 iv.lo
      let d1Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c 1 iv.bonusMode iv.b0 a1p1 a1p2 a1p3 iv.hi
      let d2Lo := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.bonusMode iv.b1 a2p1 a2p2 a2p3 iv.lo
      let d2Hi := evalEndpointDelta bk mLo mHi yR yN yI0 pR pN pI0 fee D2 w2 u2 d r iv.s iv.c aMax7014 iv.bonusMode iv.b1 a2p1 a2p2 a2p3 iv.hi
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
      isHi
      (if isHi then tierBankHi d r h else tierBankLo d r h).1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.1
      (if isHi then tierBankHi d r h else tierBankLo d r h).2.2.2
      yTbl pTbl ySt pSt d r h (lamStartExact d r (if isHi then mLoHi else mLoLo) (if isHi then mHiHi else mHiLo)) ivs = true) :
    checkProfileCanon isHi d r h ivs = true := by
  unfold checkProfileCanon
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok

/-- Canonical (uncached) interval list check for a split HI_lo profile (`2601 ≤ m ≤ 3460`). -/
def checkProfileCanonHiLo (d r h : Nat) (ivs : List AQInterval) : Bool :=
  let (D_t, w_t, u_t, A_t) := tierBankHi d r h
  checkIntervalListCore mLoHi mHiHiLo hMaxHi true D_t w_t u_t A_t
    (fun i => let bk := getBank i; buildWUTables bk.w bk.u)
    (fun i => let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (fun i => let bk := getBank i; statsWU bk.D bk.w bk.u)
    (fun i => let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    d r h (lamStartExact d r mLoHi mHiHiLo) ivs

/-- Canonical (uncached) interval list check for a split HI_hi profile (`3461 ≤ m ≤ 3539`). -/
def checkProfileCanonHiHi (d r h : Nat) (ivs : List AQInterval) : Bool :=
  let (D_t, w_t, u_t, A_t) := tierBankHiHi d r h
  checkIntervalListCore mLoHiHi mHiHi hMaxHi true D_t w_t u_t A_t
    (fun i => let bk := getBank i; buildWUTables bk.w bk.u)
    (fun i => let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (fun i => let bk := getBank i; statsWU bk.D bk.w bk.u)
    (fun i => let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    d r h (lamStartExact d r mLoHiHi mHiHi) ivs

theorem checkProfileCanonHiLo_of_cache {d r h : Nat} {ivs : List AQInterval}
    {yTbl pTbl : Nat → BTree Nat × BTree Nat} {ySt pSt : Nat → Nat × Nat × Nat × Nat} {mask : Nat → Bool}
    (hhyT : ∀ i < NUM_BANKS, yTbl i = let bk := getBank i; buildWUTables bk.w bk.u)
    (hhyS : ∀ i < NUM_BANKS, ySt i = let bk := getBank i; statsWU bk.D bk.w bk.u)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl i = let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (hhpS : ∀ i, mask i = true → pSt i = let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    (hok : checkIntervalListCore mLoHi mHiHiLo hMaxHi true
      (tierBankHi d r h).1 (tierBankHi d r h).2.1 (tierBankHi d r h).2.2.1 (tierBankHi d r h).2.2.2
      yTbl pTbl ySt pSt d r h (lamStartExact d r mLoHi mHiHiLo) ivs = true) :
    checkProfileCanonHiLo d r h ivs = true := by
  unfold checkProfileCanonHiLo
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok

theorem checkProfileCanonHiHi_of_cache {d r h : Nat} {ivs : List AQInterval}
    {yTbl pTbl : Nat → BTree Nat × BTree Nat} {ySt pSt : Nat → Nat × Nat × Nat × Nat} {mask : Nat → Bool}
    (hhyT : ∀ i < NUM_BANKS, yTbl i = let bk := getBank i; buildWUTables bk.w bk.u)
    (hhyS : ∀ i < NUM_BANKS, ySt i = let bk := getBank i; statsWU bk.D bk.w bk.u)
    (hmask : ivs.all (fun iv => mask iv.bankIdx) = true)
    (hhpT : ∀ i, mask i = true → pTbl i = let bk := getBank i; buildWUTables (bk.w - r) (bk.u - h))
    (hhpS : ∀ i, mask i = true → pSt i = let bk := getBank i; statsWU (bk.D - d) (bk.w - r) (bk.u - h))
    (hok : checkIntervalListCore mLoHiHi mHiHi hMaxHi true
      (tierBankHiHi d r h).1 (tierBankHiHi d r h).2.1 (tierBankHiHi d r h).2.2.1 (tierBankHiHi d r h).2.2.2
      yTbl pTbl ySt pSt d r h (lamStartExact d r mLoHiHi mHiHi) ivs = true) :
    checkProfileCanonHiHi d r h ivs = true := by
  unfold checkProfileCanonHiHi
  dsimp only
  exact checkIntervalListCore_of_cache hhyT hhyS hmask hhpT hhpS hok

end Koala7000.Anchor25QCert
