set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! Pure rank tables and support statistics shared by all interval checks. -/
namespace Koala7000.Anchor25QCert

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

/-! ### 2. Balanced Binary Tree (`BTree`, Depth 10 = 1024 Leaves) -/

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

/-! ### 3. Difference-Array Rank Tables (`quadraticTables`) -/

/-- Compressed literal on a range where the second differences are constant.
The computed table is still checked for equality by the kernel. -/
def quadraticTree : Nat → Nat → Nat → Nat → BTree Nat
  | 0, a, _, _ => .leaf a
  | d+1, a, b, c =>
    let h := 2^d
    .node (quadraticTree d a b c)
      (quadraticTree d (a + h*b + h*(h-1)/2*c) (b+h*c) c)

def TDEPTH : Nat := 10 -- 2^10 = 1024 = SMAX

def addDiff (t : BTree Int) (idx : Nat) (δ : Int) : BTree Int :=
  if Nat.ble 1024 idx then t else t.addAt TDEPTH idx δ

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

/-- Builds `(baseTree, tailTree)` of depth 10 (`Nat` trees):
- `baseTree.get 0 10 S = ∑_{q < w} triLayerRank S q w w u` for `S < 1024`,
- `tailTree.get 0 10 S = ∑_{m ≤ S} triLayerRank m w w w u` for `S < 1024`. -/
def quadraticTables (w u : Nat) : BTree Nat × BTree Nat :=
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

/-- First differences of the two columns, at stride three. The intermediate
terms at t+2 cancel for the first column. -/
def pushTwo (t r : Nat) (h : BTree Int) : BTree Int :=
  let h := addDiff h t 1
  let h := addDiff h (t+1) 1
  let h := addDiff h (t+r) (-1)
  let h := addDiff h (t+r+1) (-1)
  let h := addDiff h (t+r+2) (-1)
  addDiff h (t+2+3*r) 1

def pushThree (t r m : Nat) (h : BTree Int) : BTree Int :=
  let b : Int := ↑(m-r : Nat)
  let h := addDiff h t b
  let h := addDiff h (t+3) (1-b)
  let h := addDiff h (t+3*(r+1)) (-(↑m+1))
  addDiff h (t+3*(r+2)) ↑m

def columns (w u : Nat) : Nat → BTree Int → BTree Int → BTree Int × BTree Int
  | 0, h, g => (h,g)
  | a+1, h, g =>
    let r := nmin a (nmin (w-a) u)
    let t := 2*(a-r)+1
    columns w u a (pushTwo t r h) (pushThree t r (w-a) g)

def blank : BTree Int := BTree.mkConst 0 TDEPTH

def oldLists (w u : Nat) : List Int × List Int :=
  let z := quadraticTables.loopQ w u w blank blank
  (z.1.toList,z.2.toList)

def newLists (w u : Nat) : List Int × List Int :=
  let z := columns w u w blank blank
  (stride3List z.1.toList,stride3List z.2.toList)

def finishTables (w u : Nat) (p : List Int × List Int) : BTree Nat × BTree Nat :=
  let baseRaw := zipAdd (stride2List p.1) (stride3List p.2)
  let baseN := (prefSumZ (prefSumZ baseRaw)).map Int.toNat
  let th2 := quadraticTables.loopTail w u (w+1) blank
  let tailRaw := stride2List th2.toList
  let tailN := (prefSumZ (prefSumZ (prefSumZ tailRaw))).map Int.toNat
  (BTree.ofList 0 TDEPTH baseN, BTree.ofList 0 TDEPTH tailN)

/-- Equivalent rank tables requiring only linearly many tree updates in w. -/
def buildWUTables (w u : Nat) : BTree Nat × BTree Nat :=
  finishTables w u (newLists w u)

def rankFromTables (baseT tailT : BTree Nat) (D w S : Nat) : Nat :=
  let span := D + 1 - w
  let bVal := baseT.get 0 TDEPTH S
  let tVal := tailT.get 0 TDEPTH S
  let subVal := if Nat.ble span S then tailT.get 0 TDEPTH (S - span) else 0
  bVal + tVal - subVal

end Koala7000.Anchor25QCert
