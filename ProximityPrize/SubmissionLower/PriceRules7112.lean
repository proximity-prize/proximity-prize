import ProximityPrize.SubmissionLower.QuinticBase
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
def portion (n d : ℕ) := n*100000000/d
variable {n d a b : ℕ} {x y : ℚ} {e : Dual.Entry}

/-- An upper bound for a coordinate and its lower price per point give an
    inverse population estimate. A zero denominator simply gives no estimate. -/
theorem portion_bound (hx : 0 ≤ x) (h : value n * x ≤ y) (h' : y ≤ value d) :
    value (portion n d) * x ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd,portion,value,rat]
  have hd' : 0 < value d := val_pos (Nat.pos_of_ne_zero hd)
  have he : value (portion n d) * value d ≤ value n := by
    have hi := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (n*100000000) d)
    unfold value rat portion
    push_cast at hi ⊢
    linarith only [hi]
  apply le_of_mul_le_mul_right _ hd'
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he hx).trans (h.trans h')

theorem more_portion (h : value a * x ≤ 1) (k : value b * x ≤ 1) :
    value (max a b) * x ≤ 1 := by
  rcases le_total a b with hab|hba
  · rw [max_eq_right hab]; exact k
  rw [max_eq_left hba]; exact h

structure Price where
  time : ℕ
  q : ℕ
  g : ℕ
  h : ℕ
  direct : ℕ
  other : ℕ
  jet : ℕ
  front : ℕ
  fee : ℕ
  first : ℕ
  second : ℕ

namespace Price
def size (p : Price) (hi : ℕ) :=
  max (max (portion 100000000 p.fee) (portion p.q (hi*500000)))
      (max (portion p.g p.first) (portion p.h p.second))

def quote (p : Price) (hi : ℕ) : Quote where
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

structure Covers (p : Price) (e : Dual.Entry) : Prop where
  nonneg : 0 ≤ e.N
  late : e.t ≤ value p.time
  child : value p.q * e.N ≤ e.Q
  base : value p.g * e.N ≤ e.g
  left : value p.h * e.N ≤ e.h
  direct : value p.direct * e.N ≤ e.H
  reverse : value p.other * e.N ≤ e.J
  jet : value p.jet ≤ e.g
  height : value p.front ≤ e.h
  fee : e.N ≤ value p.fee
  first : value p.g * e.N ≤ value p.first
  second : value p.h * e.N ≤ value p.second

variable {p : Price} {hi : ℕ}

theorem Covers.applies (z : p.Covers e) (he : e.Q ≤ rat 200 hi) : (p.quote hi).Applies e := by
  refine ⟨z.nonneg,z.late,z.child,?_,?_,?_⟩
  · rintro (_|_|_|i)
    · exact z.base
    · exact z.left
    · exact z.direct
    · exact z.reverse
  · rintro (_|_|_|i)
    · exact z.jet
    · exact z.height
    · change value 0 ≤ e.H; rw [show value 0 = 0 by norm_num [value,rat]];exact (mul_nonneg (val_nn _) z.nonneg).trans z.direct
    · change value 0 ≤ e.J; rw [show value 0 = 0 by norm_num [value,rat]];exact (mul_nonneg (val_nn _) z.nonneg).trans z.reverse
  · have hs : value 100000000*e.N ≤ e.N := by norm_num [value,rat]
    have hq : e.Q ≤ value (hi*500000) := he.trans_eq (by unfold value rat;push_cast;ring)
    exact more_portion (more_portion (portion_bound z.nonneg hs z.fee)
     (portion_bound z.nonneg z.child hq)) (more_portion
      (portion_bound z.nonneg le_rfl z.first) (portion_bound z.nonneg le_rfl z.second))

end Price
end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

structure Tax where
  C : ℕ
  L : ℕ
  L₀ : ℕ
  L₂ : ℕ
  base : ℕ
  s : ℕ
  axis : ℕ
  loss : ℕ
  proper : ℕ
  curve : ℕ
  low : ℕ
  high : ℕ
  g₁ : ℕ
  g₂ : ℕ
  g₃ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  A : ℕ → ℕ
  U : ℕ → ℕ
structure Tariff where
  tax : Tax
  hi : ℕ
  rect : ℕ
  slope : ℕ
  rel : ℕ
  goal : ℕ

structure Span where
  start : ℕ
  time : ℕ
  G : ℕ
  H : ℕ
  g : ℕ
  h : ℕ
  C : ℕ

def Span.r (w : Span) := if w.start ≤ 900000 then 0 else w.start-215000

def Span.cap (w : Span) (k : ℕ) :=
  if k = 9 then 2*w.C else if k=10 then w.g else if k=11 then 2*w.H else min w.G (2*w.H)

structure Bounds where
  l : ℕ
  r : ℕ
  mode : ℕ
  G : ℕ
  H : ℕ
  J : ℕ
  g : ℕ
  h : ℕ
  j : ℕ
  z : ℕ
  root : ℕ
  tick : ℕ
  fee : ℕ
  first : ℕ

def Bounds.possible (a : Bounds) (w : Span) : Bool :=
  if a.mode = 3 then decide (a.G ≤ w.G ∧ a.H ≤ w.H ∧ a.J ≤ w.H)
  else if a.mode = 2 then decide (a.G ≤ w.g ∧ a.H ≤ w.h ∧ a.J ≤ w.C)
  else if a.mode = 1 then decide (a.H ≤ w.H ∧ a.J ≤ w.C)
  else decide (a.H ≤ w.C ∧ a.J ≤ w.C)

namespace Tariff
def line (p : Tariff) (r d : ℕ) :=
  «over» (times (p.tax.base*r) (reciprocalN (p.tax.L*d))) d
def eta (p : Tariff) (r : ℕ) :=
  let y := r+170000
  y*y*p.goal / max (p.rect*1000000) (10*p.slope*y+1000000*p.rel)
def cart (p : Tariff) (r : ℕ) :=
  let c := p.tax.C
  let t := if 4000000 ≤ r ∧ c ≤ 2000000000 then (100*c+100)/101 else c
  p.line r (overUp t r)
def pay (p : Tariff) (r n : ℕ) := if r = 0 then 0 else min (p.eta r) (max (p.cart r) n)
def project (p : Tariff) (r d cap : ℕ) :=
  p.pay r (min (p.line r (timesUp 101000000 d)) («over» (p.tax.base*r) (8*cap)))

def fixed (p : Tariff) (k : ℕ) (w : Span) : Price :=
  let x := max w.G w.H + 38*unit
  let u := «over» unit (timesUp p.tax.curve (timesUp x x))
  let proper := «over» unit (max 6000000 (timesUp p.tax.proper (w.C+35*unit)))
  let q := p.pay w.r 0
  if k=1 then ⟨w.time,q,0,0,proper,0,0,0,251*unit,0,0⟩
  else if k=2 then ⟨w.time,q,0,0,0,«over» unit 3030000,0,0,251*unit,0,0⟩
  else ⟨w.time,q,0,u,u,0,0,0,251*unit,0,w.H⟩

def direct (p : Tariff) (w : Span) (k l u cap top q : ℕ) : Price :=
  let a := perDegree l u cap top
  let b := max (a/2+u) (times p.tax.s q)
  let jet := k ≠ 9 ∧ k ≠ 11
  ⟨w.time,q,if jet then a else 0,if k=9 then 0 else b,b,a/2,
    if jet ∧ 0 < a then l else 0,if k ≠ 9 ∧ 0 < b then l/2 else 0,
    251*unit,if k=10 then w.g else w.G,if k=10 then w.h else w.H⟩

def inv (d r v : ℕ) :=
  let z := (unit+v+1)/2
  let t := timesUp 182300000 d
  if r=0 then jetDegreeN d else
  max (max (jetDegreeN d) (overUp (2*unit) r)) (max (t+overUp unit r) (overUp t z+overUp z r))

def curvePrice (p : Tariff) (w : Span) (k l d v y : ℕ) : Price :=
  let f := p.tax
  if k ≤ 11 then
    let u := «over» (f.low*reciprocalN (f.L₀*lowDegreeN d)) (lowDegreeN d)
    let q := p.project w.r (lowDegreeN d) w.C
    p.direct w k l u (if k=9 then w.C else if k=10 then min w.C w.h else w.H)
      (if k=9 then 417619641 else 251*unit) q
  else
    let h := w.H-l/2
    let n := reciprocalN (f.L₂*d)
    let u := if k=12 then «over» (f.high*n) (areaCostN d) else if k=13 then
      «over» unit (timesUp f.g₁ (timesUp d d)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp d h))
      else 0
    let top := if k=14 ∧ 0 < n then min (251*unit)
      (timesUp f.d₁ (timesUp d h)+timesUp f.d₂ y) else 251*unit
    let q := p.project w.r (if k=12 then jetDegreeN d else inv d w.r v) w.H
    p.direct w k l u w.H top q

def roots (p : Tariff) (w : Span) (k l d v y : ℕ) : Bool :=
  let n := reciprocalN (p.tax.L₂*d)
  let x := overUp (timesUp (timesUp d d) (w.H-l/2)) n
  decide ((13 ≤ k → (unit+timesUp 119700000 d)*unit ≤ v^2) ∧
    (k=14 → 0 < n → x^3 * unit ≤ y^4))

def stripCharge (p : Tariff) (a : Bounds) (r i root : ℕ) :=
  let C := p.tax.C
  let A := p.tax.A i
  let U := p.tax.U i
  if a.z*C*C ≤ A*r*r then (A*r*r/C + a.z*(C-r*a.tick)-U*r)/unit
  else (root-a.z*a.tick-U)*r/unit

def axisPrice (p : Tariff) (w : Span) (a : Bounds) (i rt : ℕ) : Price :=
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
    if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else w.H⟩
end Tariff
end Iris71.Certificate.Corridor.Auction
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 800000
set_option maxRecDepth 25000

structure Sheet where
  law : Tariff
  rate : Scheme
  n : ℕ
  tick : ℕ → ℕ
  row : ℕ → Span
  book : ℕ → Bounds

structure Part where
  i : ℕ
  j : ℕ
  lo : ℕ
  hi : ℕ
  tag : ℕ

structure Script where
  kind : ℕ
  first : ℕ
  op : ℕ → ℕ
  root : ℕ → ℕ

def Sheet.window (m : Sheet) (p : Part) : Span :=
  {m.row p.j with start := m.tick p.i, time := m.tick p.j}

def Sheet.beginAt (m : Sheet) (s : Script) : Part :=
  ⟨0,m.n,15000000,2*(m.row m.n).C,s.first⟩

def Sheet.top (m : Sheet) (p : Part) (k : ℕ) := min p.hi ((m.window p).cap k)

def Sheet.child (m : Sheet) (p : Part) (k t : ℕ) (right : Bool) : Part :=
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

def Sheet.ticket (m : Sheet) (p : Part) (k v y : ℕ) : Price :=
  if k ≤ 3 then m.law.fixed k (m.window p)
  else if k < 9 then m.law.axisPrice (m.window p) (m.book p.tag) (v%16) (v/16)
  else m.law.curvePrice (m.window p) k p.lo (m.top p k) v y

def Sheet.vacant (m : Sheet) (p : Part) (k : ℕ) :=
  if k ≤ 3 then false
  else if k < 9 then !(m.book p.tag).possible (m.window p)
  else decide (m.top p k < p.lo)

def Sheet.legal (m : Sheet) (p : Part) (k v y : ℕ) : Bool :=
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

def Sheet.leaf (m : Sheet) (p : Part) (k v y : ℕ) : Bool :=
  m.vacant p k || (m.legal p k v y && m.earned (m.ticket p k v y))

def Script.check (m : Sheet) (s : Script) : ℕ → Part → ℕ → Bool
  | 0, _, _ => false
  | n+1, p, i =>
    let c := s.op i
    let t := c%4
    if t=0 then m.leaf p s.kind (c/4) (s.root i)
    else
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) &&
        s.check m n (m.child p s.kind t false) (i+1)) &&
        s.check m n (m.child p s.kind t true) (i+c/4)

def Script.fits (s : Script) (m : Sheet) := s.check m 30 (m.beginAt s) 0

variable {m : Sheet} {s : Script} {p : Part} {n i k : ℕ} {e : Entry} {P : ℕ → Prop}

structure Part.Holds (p : Part) (m : Sheet) (k : ℕ) (P : ℕ → Prop) (e : Entry) : Prop where
  order : p.i ≤ p.j
  stop : p.j ≤ m.n
  before : value (m.tick p.i) ≤ e.t
  after : e.t ≤ value (m.tick p.j)
  path : P p.tag
  near : 9 ≤ k → value p.lo ≤ e.G
  far : 9 ≤ k → e.G ≤ value p.hi

structure RouteData (m : Sheet) (k : ℕ) (P : ℕ → Prop) (e : Entry) : Prop where
  split : ∀ a, 3 < k → k < 9 → P a → (m.book a).l ≠ 0 →
    P (m.book a).l ∨ P (m.book a).r
  cap : ∀ p : Part, p.Holds m k P e → 9 ≤ k → e.G ≤ value ((m.window p).cap k)
  axis : ∀ p : Part, p.Holds m k P e → 3 < k → k < 9 →
    (m.book p.tag).possible (m.window p) = true
  prices : ∀ (p : Part) (v y : ℕ), p.Holds m k P e →
    m.legal p k v y = true → (m.ticket p k v y).Covers e

theorem RouteData.high (h : RouteData m k P e) (hp : p.Holds m k P e) (hk : 9 ≤ k) :
    e.G ≤ value (m.top p k) := by
  unfold Sheet.top
  rcases le_total p.hi ((m.window p).cap k) with hl|hr
  · rw [min_eq_left hl]; exact hp.far hk
  rw [min_eq_right hr]; exact h.cap p hp hk

theorem RouteData.occupied (h : RouteData m k P e) (hp : p.Holds m k P e) :
    m.vacant p k = false := by
  unfold Sheet.vacant
  split_ifs with h₁ h₂
  · rfl
  · simp only [h.axis p hp (by omega) h₂,Bool.not_true]
  have he := val_le.mp ((hp.near (by omega)).trans (h.high hp (by omega)))
  exact decide_eq_false (Nat.not_lt.mpr he)

theorem RouteData.branch {t : ℕ} (h : RouteData m k P e) (hp : p.Holds m k P e)
    (ok : t=1 ∨ 9 ≤ k ∨ 3 < k ∧ (m.book p.tag).l ≠ 0) :
    (m.child p k t false).Holds m k P e ∨ (m.child p k t true).Holds m k P e := by
  have ha := hp.order
  have hb := hp.stop
  have h₀ : p.i ≤ (p.i+p.j)/2 := by omega
  have h₁ : (p.i+p.j)/2 ≤ p.j := by omega
  by_cases ht : t = 1
  · subst t
    rcases le_total e.t (value (m.tick ((p.i+p.j)/2))) with hl|hr
    · exact Or.inl ⟨h₀,h₁.trans hb,hp.before,hl,hp.path,hp.near,hp.far⟩
    exact Or.inr ⟨h₁,hp.stop,hr,hp.after,hp.path,hp.near,hp.far⟩
  by_cases hk : k < 9
  · have hx : 3 < k ∧ (m.book p.tag).l ≠ 0 :=
      (ok.resolve_left ht).resolve_left (not_le.mpr hk)
    simp only [Sheet.child,if_neg ht,if_pos hk,Bool.true_eq_false,if_true,if_false]
    rcases h.split p.tag hx.1 hk hp.path hx.2 with hl|hr
    · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hl,hp.near,hp.far⟩
    exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hr,hp.near,hp.far⟩
  simp only [Sheet.child,if_neg ht,if_neg hk,Bool.true_eq_false,if_true,if_false]
  rcases le_total e.G (value ((p.lo+m.top p k)/2)) with hl|hr
  · exact Or.inl ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,hp.near,fun _ => hl⟩
  exact Or.inr ⟨hp.order,hp.stop,hp.before,hp.after,hp.path,fun _ => hr,h.high hp⟩

def Covered (m : Sheet) (e : Entry) := ∃ a : Price, a.Covers e ∧ m.earned a = true

theorem Script.sound (h : RouteData m s.kind P e) (hp : p.Holds m s.kind P e)
    (hc : s.check m n p i = true) : Covered m e := by
  induction n generalizing p i with
  | zero => simp [check] at hc
  | succ n ih =>
    rw [check] at hc
    split at hc
    · simp only [Sheet.leaf,h.occupied hp,Bool.false_or,Bool.and_eq_true] at hc
      exact ⟨_,h.prices p _ _ hp hc.1,hc.2⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases h.branch hp hc.1.1 with hl|hr
    · exact ih hl hc.1.2
    exact ih hr hc.2

end Iris71.Certificate.Corridor.Auction
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
inductive Passed (m : Sheet) : List Script → Prop where
  | nil : Passed m []
  | step {s : Script} {l : List Script} (fit : s.fits m = true) (tail : Passed m l) :
      Passed m (s::l)
theorem Passed.mem {m : Sheet} {s : Script} {l : List Script} (h : Passed m l)
    (hs : s ∈ l) : s.fits m = true := by
  induction h with
  | nil => simp at hs
  | step a _ ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; exact a
    exact ih h

structure QuotePanel where
  sheet : Sheet
  stop : ℕ
  scripts : List Script

def QuotePanel.free (p : QuotePanel) : Price :=
  ⟨p.stop,p.sheet.law.pay (p.stop-215000) 0,0,0,0,0,0,0,251*unit,0,0⟩

structure Verified (p : QuotePanel) : Prop where
  free : p.sheet.earned p.free = true
  rows : Passed p.sheet p.scripts

def QuotePanel.Classified (p : QuotePanel) (e : Entry) : Prop :=
  p.free.Covers e ∨ ∃ s ∈ p.scripts, ∃ P : ℕ → Prop, RouteData p.sheet s.kind P e ∧
    (p.sheet.beginAt s).Holds p.sheet s.kind P e

theorem Verified.covered {p : QuotePanel} {e : Entry} (h : Verified p) (he : p.Classified e) :
    Covered p.sheet e := by
  rcases he with u|⟨s,hs,P,hp,hq⟩
  · exact ⟨p.free,u,h.free⟩
  exact Script.sound hp hq (h.rows.mem hs)
end Iris71.Certificate.Corridor.Auction

namespace Iris71.Certificate.Corridor.Auction
namespace Script

/-- Subtree check indexed by a path of branch choices. -/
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
      simp only [List.nil_append, branch] at a b ⊢
      by_cases h : s.op i%4 = 0
      · simpa only [if_pos h, Bool.false_or] using a
      simp only [if_neg h, Bool.and_eq_true, Bool.false_eq_true, if_false, if_true] at a b
      rw [Script.check]
      simp only [if_neg h, Bool.and_eq_true]
      exact ⟨⟨a.1, a.2⟩, b.2⟩
  | cons r rs ih =>
    cases n with
    | zero => simp [branch] at a
    | succ n =>
      simp only [List.cons_append, branch] at a b ⊢
      by_cases h : s.op i%4 = 0
      · simpa only [if_pos h] using a
      simp only [if_neg h, Bool.and_eq_true] at a b ⊢
      exact ⟨a.1, ih _ _ _ a.2 b.2⟩

def bits (d mask : Nat) : List Bool :=
  match d with
  | 0 => []
  | d+1 => bits d (mask / 2) ++ [mask % 2 == 1]

def pc (s : Script) (m : Sheet) (d mask : Nat) : Bool :=
  s.branch m (bits d mask) 30 (m.beginAt s) 0

private theorem step (s : Script) (m : Sheet) (d mask : Nat)
    (a : s.pc m (d+1) (2*mask) = true) (b : s.pc m (d+1) (2*mask+1) = true) :
    s.pc m d mask = true := by
  have h0 : bits (d+1) (2*mask) = bits d mask ++ [false] := by
    simp [bits, show (2*mask)/2 = mask by omega, show (2*mask)%2 = 0 by omega]
  have h1 : bits (d+1) (2*mask+1) = bits d mask ++ [true] := by
    simp [bits, show (2*mask+1)/2 = mask by omega, show (2*mask+1)%2 = 1 by omega]
  unfold pc at a b ⊢
  rw [h0] at a
  rw [h1] at b
  exact glue s m (bits d mask) 30 (m.beginAt s) 0 a b

theorem g8 (s : Script) (m : Sheet)
    (c0 : s.pc m 3 0 = true) (c1 : s.pc m 3 1 = true)
    (c2 : s.pc m 3 2 = true) (c3 : s.pc m 3 3 = true)
    (c4 : s.pc m 3 4 = true) (c5 : s.pc m 3 5 = true)
    (c6 : s.pc m 3 6 = true) (c7 : s.pc m 3 7 = true) :
    s.fits m = true :=
  step s m 0 0
    (step s m 1 0 (step s m 2 0 c0 c1) (step s m 2 1 c2 c3))
    (step s m 1 1 (step s m 2 2 c4 c5) (step s m 2 3 c6 c7))

theorem g16 (s : Script) (m : Sheet)
    (c0 : s.pc m 4 0 = true) (c1 : s.pc m 4 1 = true)
    (c2 : s.pc m 4 2 = true) (c3 : s.pc m 4 3 = true)
    (c4 : s.pc m 4 4 = true) (c5 : s.pc m 4 5 = true)
    (c6 : s.pc m 4 6 = true) (c7 : s.pc m 4 7 = true)
    (c8 : s.pc m 4 8 = true) (c9 : s.pc m 4 9 = true)
    (c10 : s.pc m 4 10 = true) (c11 : s.pc m 4 11 = true)
    (c12 : s.pc m 4 12 = true) (c13 : s.pc m 4 13 = true)
    (c14 : s.pc m 4 14 = true) (c15 : s.pc m 4 15 = true) :
    s.fits m = true :=
  g8 s m
    (step s m 3 0 c0 c1) (step s m 3 1 c2 c3)
    (step s m 3 2 c4 c5) (step s m 3 3 c6 c7)
    (step s m 3 4 c8 c9) (step s m 3 5 c10 c11)
    (step s m 3 6 c12 c13) (step s m 3 7 c14 c15)

end Script
end Iris71.Certificate.Corridor.Auction
