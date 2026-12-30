import ProximityPrize.SubmissionLower.QuinticKinetics
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
def portion (n d : Nat) := n*100000000/d
structure Price where
  time : Nat
  q : Nat
  g : Nat
  h : Nat
  direct : Nat
  other : Nat
  jet : Nat
  front : Nat
  fee : Nat
  first : Nat
  second : Nat

namespace Price
def size (p : Price) (hi : Nat) :=
  max (max (portion 100000000 p.fee) (portion p.q (hi*500000)))
      (max (portion p.g p.first) (portion p.h p.second))

def quote (p : Price) (hi : Nat) : Quote where
  time := p.time
  q := p.q
  rate := fun i => match i with
    | 0 => p.g
    | 1 => p.h
    | 2 => p.direct
    | _ => p.other
  one := fun i => match i with
    | 0 => p.jet
    | 1 => p.front
    | _ => 0
  size := p.size hi

end Price
structure Tax where
  C : Nat
  L : Nat
  L₀ : Nat
  L₂ : Nat
  base : Nat
  s : Nat
  axis : Nat
  loss : Nat
  proper : Nat
  curve : Nat
  low : Nat
  high : Nat
  g₁ : Nat
  g₂ : Nat
  g₃ : Nat
  d₁ : Nat
  d₂ : Nat
  A : Nat → Nat
  U : Nat → Nat
def Tax.lowAt (f : Tax) (k : Nat) : Nat := f.low + if k=10 then 419 else 1025
structure Tariff where
  tax : Tax
  hi : Nat
  rect : Nat
  slope : Nat
  rel : Nat
  goal : Nat

structure Span where
  start : Nat
  time : Nat
  G : Nat
  H : Nat
  g : Nat
  h : Nat
  C : Nat
  reverse : Nat

def Span.J (w : Span) := max w.H w.reverse

def Span.r (w : Span) := if w.start ≤ 900000 then 0 else w.start-215000

def Span.cap (w : Span) (k : Nat) :=
  if k = 9 then 2*w.C else if k=10 then w.g else if k=11 then 2*w.J else min w.G (2*w.H)

structure Bounds where
  l : Nat
  r : Nat
  mode : Nat
  G : Nat
  H : Nat
  J : Nat
  g : Nat
  h : Nat
  j : Nat
  z : Nat
  root : Nat
  tick : Nat
  fee : Nat
  first : Nat

def Bounds.large (a : Bounds) : Bounds :=
  if a.fee < 25100000000 then a else
    let z := a.z*251/265
    let reduce := fun n : Nat => n*251/265
    let root := (a.root+a.tick*a.z)*9731/10000-a.tick*z
    {a with fee := 26500000000, g := reduce a.g, h := reduce a.h, j := reduce a.j, z := z, root := root, first := a.first*9731/10000}

def SheetLimit (f : Nat → Bounds) (tag k v : Nat) : Nat :=
  if 3 < k ∧ k < 9 ∧ 0 < v ∧ (f tag).fee = 26500000000 then
    v%16+(v/16*9731/10000)*16
  else v

def Bounds.possible (a : Bounds) (w : Span) : Bool :=
  if a.mode = 3 then decide (a.G ≤ w.G ∧ a.H ≤ w.H ∧ a.J ≤ w.J)
  else if a.mode = 2 then decide (a.G ≤ w.g ∧ a.H ≤ w.h ∧ a.J ≤ w.C)
  else if a.mode = 1 then decide (a.H ≤ w.J ∧ a.J ≤ w.C)
  else decide (a.H ≤ w.C ∧ a.J ≤ w.C)

namespace Tariff
def line (p : Tariff) (r d : Nat) :=
  «over» (times (p.tax.base*r) (reciprocalN (p.tax.L*d))) d
def eta (p : Tariff) (r : Nat) :=
  let y := r+170000
  y*y*p.goal / max (p.rect*1000000) (10*p.slope*y+1000000*p.rel)
def cart (p : Tariff) (r : Nat) :=
  let c := p.tax.C
  let t := if 4000000 ≤ r ∧ c ≤ 2000000000 then (100*c+100)/101 else c
  p.line r (overUp t r)
def pay (p : Tariff) (r n : Nat) := if r = 0 then 0 else min (p.eta r) (max (p.cart r) n)
def project (p : Tariff) (r d cap : Nat) :=
  p.pay r (min (p.line r (timesUp 101000000 d)) («over» (p.tax.base*r) (8*cap)))

def fixed (p : Tariff) (k : Nat) (w : Span) : Price :=
  let x := max w.G w.J + 38*unit
  let u := «over» unit (timesUp p.tax.curve (timesUp x x))
  let proper := «over» unit (max 6000000 (timesUp p.tax.proper (w.C+35*unit)))
  let q := p.pay w.r 0
  if k=1 then ⟨w.time,q,0,0,proper,0,0,0,265*unit,0,0⟩
  else if k=2 then ⟨w.time,q,0,0,0,«over» unit 3030000,0,0,265*unit,0,0⟩
  else ⟨w.time,q,0,u,u,0,0,0,265*unit,0,w.J⟩

def direct (p : Tariff) (w : Span) (k l u cap top q : Nat) : Price :=
  let a := perDegree l u cap top
  let b := max (a/2+u) (times p.tax.s q)
  let jet := k ≠ 9 ∧ k ≠ 11
  ⟨w.time,q,if jet then a else 0,if k=9 then 0 else b,b,a/2,
    if jet ∧ 0 < a then l else 0,if k ≠ 9 ∧ 0 < b then l/2 else 0,
    265*unit,if k=10 then w.g else w.G,if k=10 then w.h else if k=11 then w.J else w.H⟩

def jetAtN (d r : Nat) :=
  if 16*unit*unit ≤ 5*d*r then timesUp 315000000 d else jetDegreeN d

def inv (d r v : Nat) :=
  let z := (unit+v+1)/2
  let t := timesUp 182300000 d
  if r=0 then jetDegreeN d else
  max (max (jetAtN d r) (overUp (2*unit) r)) (max (t+overUp unit r) (overUp t z+overUp z r))

def curvePrice (p : Tariff) (w : Span) (k l d v y : Nat) : Price :=
  let f := p.tax
  if k ≤ 11 then
    let u := «over» (f.lowAt k*reciprocalN (f.L₀*lowDegreeN d)) (lowDegreeN d)
    let q := p.project w.r (lowDegreeN d) w.C
    p.direct w k l u (if k=9 then w.C else if k=10 then min w.C w.h else if k=11 then w.J else w.H)
      (if k=9 then 417619641 else 265*unit) q
  else
    let h := w.H-l/2
    let n := reciprocalN (f.L₂*d)
    let u := if k=12 then «over» (f.high*n) (areaCostN d) else if k=13 then
      «over» unit (timesUp f.g₁ (timesUp d d)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp d h))
      else 0
    let top := if k=14 ∧ 0 < n then min (265*unit)
      (timesUp f.d₁ (timesUp d (w.J-l/2))+timesUp f.d₂ y) else 265*unit
    let q := p.project w.r (if k=12 then jetAtN d w.r else inv d w.r v) w.H
    p.direct w k l u w.H top q

def roots (p : Tariff) (w : Span) (k l d v y : Nat) : Bool :=
  let n := reciprocalN (p.tax.L₂*d)
  let x := overUp (timesUp (timesUp d d) (w.J-l/2)) n
  decide ((13 ≤ k → (unit+timesUp 119700000 d)*unit ≤ v^2) ∧
    (k=14 → 0 < n → x^3 * unit ≤ y^4))

def stripCharge (p : Tariff) (a : Bounds) (r i root : Nat) :=
  let C := p.tax.C
  let A := p.tax.A i
  let U := p.tax.U i
  if a.z*C*C ≤ A*r*r then (A*r*r/C + a.z*(C-r*a.tick)-U*r)/unit
  else (root-a.z*a.tick-U)*r/unit

def axisPrice (p : Tariff) (w : Span) (a : Bounds) (i rt : Nat) : Price :=
  let r := w.r
  let f := p.tax
  let C := f.C
  let t := times a.root r
  let b := if a.z*C*C ≤ 52152*r*r*unit ∧ 28*r ≤ C then
      max t («over» (times (52152*r) r) C+times a.z (C-28*r)) else t
  let u := if f.L ≤ 68998 ∧ C ≤ 1960000000 then min f.loss (2090000000-280*r) else f.loss
  let y := if i = 0 then 0 else min (p.stripCharge a r 0 a.first) (p.stripCharge a r i rt)
  let amount := if a.z=0 then 0 else times f.axis (max y (b-timesUp u r))
  let q := p.pay r amount
  let v := p.hi * 500000
  let g := max a.g («over» (times a.G q) v)
  let h := max (max a.h («over» (times a.H q) v)) (times f.s q)
  let j := max a.j («over» (times a.J q) v)
  ⟨w.time,q,if 2 ≤ a.mode then g else 0,if a.mode=0 then 0 else h,h,j,
    if 2 ≤ a.mode then a.G else 0,if a.mode=0 then 0 else a.H,a.fee,
    if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else if a.mode=1 then w.J else w.H⟩
end Tariff
structure Sheet where
  law : Tariff
  rate : Scheme
  n : Nat
  tick : Nat → Nat
  row : Nat → Span
  book : Nat → Bounds

structure Part where
  i : Nat
  j : Nat
  lo : Nat
  hi : Nat
  tag : Nat

structure Script where
  kind : Nat
  first : Nat
  op : Nat → Nat
  root : Nat → Nat

def Sheet.window (m : Sheet) (p : Part) : Span :=
  {m.row p.j with start := m.tick p.i, time := m.tick p.j}

def Sheet.beginAt (m : Sheet) (s : Script) : Part :=
  ⟨0,m.n,15000000,2*(m.row m.n).C,s.first⟩

def Sheet.top (m : Sheet) (p : Part) (k : Nat) := min p.hi ((m.window p).cap k)

def Sheet.child (m : Sheet) (p : Part) (k t : Nat) (right : Bool) : Part :=
  if t = 1 then
    let a := (p.i+p.j)/2
    if right then {p with i:=a} else {p with j:=a}
  else if k < 9 then
    let b := m.book p.tag
    {p with tag:=if right then b.r else b.l}
  else
    let h := m.top p k
    let a := (p.lo+h)/2
    if right then {p with lo:=a,hi:=h} else {p with hi:=a}

def Sheet.ticket (m : Sheet) (p : Part) (k v y : Nat) : Price :=
  if k ≤ 3 then m.law.fixed k (m.window p)
  else if k < 9 then m.law.axisPrice (m.window p) (m.book p.tag) (v%16) (v/16)
  else m.law.curvePrice (m.window p) k p.lo (m.top p k) v y

def Sheet.vacant (m : Sheet) (p : Part) (k : Nat) :=
  if k ≤ 3 then false
  else if k < 9 then !(m.book p.tag).possible (m.window p)
  else decide (m.top p k < p.lo)

def Sheet.legal (m : Sheet) (p : Part) (k v y : Nat) : Bool :=
  if k ≤ 3 then true
  else if k < 9 then
    let b := m.book p.tag
    decide ((v % 16 = 0 ∧ v/16=0) ∨
      (0 < v % 16 ∧ v % 16 ≤ 10 ∧
       b.first^2 ≤ 4*m.law.tax.A 0*b.z ∧ (v/16)^2 ≤ 4*m.law.tax.A (v%16)*b.z ∧
       (m.window p).r*b.tick ≤ m.law.tax.C))
  else m.law.roots (m.window p) k p.lo (m.top p k) v y

def Sheet.earned (m : Sheet) (x : Price) :=
  decide (10000000000000000 ≤ (x.quote m.law.hi).score m.rate)

def Sheet.leaf (m : Sheet) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.legal p k v y && m.earned (m.ticket p k v y))

def Script.check (m : Sheet) (s : Script) : Nat → Part → Nat → Bool
  | 0, _, _ => false
  | n+1, p, i =>
    let c := s.op i
    let t := c%4
    if t=0 then m.leaf p s.kind (SheetLimit m.book p.tag s.kind (c/4)) (s.root i)
    else
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) &&
        s.check m n (m.child p s.kind t false) (i+1)) &&
        s.check m n (m.child p s.kind t true) (i+c/4)

def Script.fits (s : Script) (m : Sheet) := s.check m 30 (m.beginAt s) 0

inductive Passed (m : Sheet) : List Script → Prop where
  | nil : Passed m []
  | step {s : Script} {l : List Script} (fit : s.fits m = true) (tail : Passed m l) :
      Passed m (s::l)
structure QuotePanel where
  sheet : Sheet
  stop : Nat
  scripts : List Script

def QuotePanel.free (p : QuotePanel) : Price :=
  ⟨p.stop,p.sheet.law.pay (p.stop-215000) 0,0,0,0,0,0,0,265*unit,0,0⟩

structure Verified (p : QuotePanel) : Prop where
  free : p.sheet.earned p.free = true
  rows : Passed p.sheet p.scripts

end Iris71.Certificate.Corridor.Auction

namespace Iris71.Certificate.Corridor.Auction
namespace Script

/-- A certificate may be checked one subtree at a time. At a leaf, only
the leftmost obligation needs to repeat the leaf computation. -/
def branch (s : Script) (m : Sheet) : List Bool → Nat → Part → Nat → Bool
  | [], n, p, i => s.check m n p i
  | _::_, 0, _, _ => false
  | r::rs, n+1, p, i =>
    let c := s.op i
    let t := c%4
    if t=0 then r || s.check m (n+1) p i
    else decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) &&
      s.branch m rs n (m.child p s.kind t r) (if r then i+c/4 else i+1)

theorem glue (s : Script) (m : Sheet) (rs : List Bool) (n : Nat) (p : Part) (i : Nat)
    (a : s.branch m (rs ++ [false]) n p i = true)
    (b : s.branch m (rs ++ [true]) n p i = true) :
    s.branch m rs n p i = true := by
  induction rs generalizing n p i with
  | nil =>
    cases n with
    | zero => simp [branch] at a
    | succ n =>
      simp only [List.nil_append,branch] at a b ⊢
      by_cases h : s.op i%4 = 0
      · simpa only [if_pos h,Bool.false_or] using a
      simp only [if_neg h,Bool.and_eq_true,Bool.false_eq_true,if_false,if_true] at a b
      rw [Script.check]
      simp only [if_neg h,Bool.and_eq_true]
      exact ⟨⟨a.1,a.2⟩,b.2⟩
  | cons r rs ih =>
    cases n with
    | zero => simp [branch] at a
    | succ n =>
      simp only [List.cons_append,branch] at a b ⊢
      by_cases h : s.op i%4 = 0
      · simpa only [if_pos h] using a
      simp only [if_neg h,Bool.and_eq_true] at a b ⊢
      exact ⟨a.1,ih _ _ _ a.2 b.2⟩

def piece (s : Script) (m : Sheet) (rs : List Bool) :=
  s.branch m rs 30 (m.beginAt s) 0 = true

theorem gluePiece (s : Script) (m : Sheet) (rs : List Bool)
    (a : s.piece m (rs ++ [false])) (b : s.piece m (rs ++ [true])) : s.piece m rs :=
  glue s m rs 30 (m.beginAt s) 0 a b

theorem donePiece (s : Script) (m : Sheet) (a : s.piece m []) : s.fits m = true := a
end Script
end Iris71.Certificate.Corridor.Auction
