import ProximityPrize.SubmissionLower.QuinticKinetics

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

section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

private abbrev cbvNN (x : Nat) (k : Nat → Nat) : Nat := k x
private theorem cbvNN_eq (x : Nat) (k : Nat → Nat) : cbvNN x k = k x := rfl

private abbrev cbvNB (x : Nat) (k : Nat → Bool) : Bool := k x
private theorem cbvNB_eq (x : Nat) (k : Nat → Bool) : cbvNB x k = k x := rfl
private theorem cbvNB_congr {x y : Nat} {f g : Nat → Bool}
    (hxy : x = y) (hfg : ∀ z, f z = g z) : cbvNB x f = g y := by
  subst hxy; rw [cbvNB_eq]; exact hfg _

private theorem pr_add (a b : Nat) : Nat.add a b = a + b := rfl
private theorem pr_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem pr_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem pr_div (a b : Nat) : Nat.div a b = a / b := rfl
private theorem pr_mod (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem pr_pow2 (x : Nat) : x ^ 2 = x * x := by simp [Nat.pow_succ, Nat.pow_zero]
private theorem pr_pow3 (x : Nat) : x ^ 3 = x * x * x := by simp [Nat.pow_succ, Nat.pow_zero]
private theorem pr_pow4 (x : Nat) : x ^ 4 = (x * x) * (x * x) := by
  simp [Nat.pow_succ, Nat.pow_zero]; ac_rfl
private theorem pr_52152 : 52152 * unit = 5215200000000 := by decide
private theorem pr_c35 : (3500000000 : Nat) = 35 * unit := by decide
private theorem pr_c38 : (3800000000 : Nat) = 38 * unit := by decide
private theorem pr_c251 : (25100000000 : Nat) = 251 * unit := by decide
private theorem pr_c303 : (3300330033 : Nat) = «over» unit 3030000 := by decide

private theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => exact (decide_eq_true (Nat.ble_eq.mp h)).symm
  | false =>
    have hne : ¬(a ≤ b) := by intro h1; rw [Nat.ble_eq.mpr h1] at h; exact Bool.noConfusion h
    exact (decide_eq_false hne).symm

private theorem match_and_eq {b1 b2 c1 c2 : Bool} (h1 : b1 = b2) (h2 : c1 = c2) :
    (match (generalizing := false) b1 with | false => false | true => c1) = (b2 && c2) := by
  subst h1; subst h2; cases b1 <;> rfl

private theorem cbvNB3_congr {x1 x2 x3 y1 y2 y3 : Nat} (f : Nat → Nat → Nat → Bool)
    (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) :
    (cbvNB x1 fun a => cbvNB x2 fun b => cbvNB x3 fun c => f a b c) = f y1 y2 y3 := by
  subst h1; subst h2; subst h3; rfl

private def minN (x y : Nat) : Nat :=
  cbvNN x fun x => cbvNN y fun y =>
  match Nat.ble x y with | true => x | false => y

private theorem minN_eq (x y : Nat) : minN x y = min x y := by
  unfold minN; rw [cbvNN_eq, cbvNN_eq]
  cases h : Nat.ble x y with
  | true => dsimp only; exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
  | false =>
    dsimp only
    have hne : ¬(Nat.ble x y = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    exact (Nat.min_eq_right (by omega)).symm

private def maxN (x y : Nat) : Nat :=
  cbvNN x fun x => cbvNN y fun y =>
  match Nat.ble x y with | true => y | false => x

private theorem maxN_eq (x y : Nat) : maxN x y = max x y := by
  unfold maxN; rw [cbvNN_eq, cbvNN_eq]
  cases h : Nat.ble x y with
  | true => dsimp only; exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm
  | false =>
    dsimp only
    have hne : ¬(Nat.ble x y = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne
    exact (Nat.max_eq_left (by omega)).symm

private def timesF (x y : Nat) : Nat := Nat.div (Nat.mul x y) 100000000
private theorem timesF_eq (x y : Nat) : timesF x y = times x y := rfl

private def overF (x y : Nat) : Nat := Nat.div (Nat.mul x 100000000) y
private theorem overF_eq (x y : Nat) : overF x y = «over» x y := rfl

private def timesUpF (x y : Nat) : Nat := Nat.add (Nat.div (Nat.mul x y) 100000000) 1
private theorem timesUpF_eq (x y : Nat) : timesUpF x y = timesUp x y := rfl

private def overUpF (x y : Nat) : Nat := Nat.add (Nat.div (Nat.mul x 100000000) y) 1
private theorem overUpF_eq (x y : Nat) : overUpF x y = overUp x y := rfl

private def recipF (z : Nat) : Nat :=
  cbvNN (Nat.sub 100000000 (Nat.add (Nat.div z 274860000) 1)) fun e =>
    minN 11235955 (Nat.div (Nat.mul (Nat.mul 1000 e) e) (Nat.mul 4001 (Nat.add 100000000 e)))

private theorem recipF_eq (z : Nat) : recipF z = reciprocalN z := by
  unfold recipF reciprocalN; rw [cbvNN_eq, minN_eq]; rfl

private def lowDegF (d : Nat) : Nat := maxN 1000000000 (timesUpF 610000000 d)
private theorem lowDegF_eq (d : Nat) : lowDegF d = lowDegreeN d := by
  unfold lowDegF lowDegreeN; rw [maxN_eq, timesUpF_eq]; rfl

private def jetDegF (d : Nat) : Nat := timesUpF 364500000 d
private theorem jetDegF_eq (d : Nat) : jetDegF d = jetDegreeN d := rfl

private def areaCostF (d : Nat) : Nat :=
  maxN (timesUpF 3720000000 d) (Nat.add (timesUpF 1330000000 (timesUpF d d)) 200000000)
private theorem areaCostF_eq (d : Nat) : areaCostF d = areaCostN d := by
  unfold areaCostF areaCostN; rw [maxN_eq]; rfl

private def perDegF (l u cap top : Nat) : Nat :=
  maxN (overF l top) (overF (timesF l u) (Nat.sub cap (Nat.div l 2)))
private theorem perDegF_eq (l u cap top : Nat) : perDegF l u cap top = perDegree l u cap top := by
  unfold perDegF perDegree; rw [maxN_eq]; rfl

private def spanRF (start : Nat) : Nat :=
  match Nat.ble start 900000 with
  | true => 0
  | false => Nat.sub start 215000

private theorem spanRF_eq (w : Span) : spanRF w.start = w.r := by
  unfold spanRF Span.r
  cases h : Nat.ble w.start 900000 with
  | true => dsimp only; simp only [Nat.ble_eq.mp h, ↓reduceIte]
  | false =>
    dsimp only
    have hne : ¬(Nat.ble w.start 900000 = true) := by rw [h]; decide
    rw [Nat.ble_eq] at hne; simp only [hne, ↓reduceIte, pr_sub]

private def spanCapF (wG wH wg wC k : Nat) : Nat :=
  match Nat.beq k 9 with
  | true => Nat.mul 2 wC
  | false =>
    match Nat.beq k 10 with
    | true => wg
    | false =>
      match Nat.beq k 11 with
      | true => Nat.mul 2 wH
      | false => minN wG (Nat.mul 2 wH)

private theorem spanCapF_eq (w : Span) (k : Nat) :
    spanCapF w.G w.H w.g w.C k = w.cap k := by
  unfold spanCapF Span.cap
  cases h9 : Nat.beq k 9 with
  | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h9, ↓reduceIte, pr_mul]
  | false =>
    have hn9 : k ≠ 9 := by intro h; subst h; exact Bool.noConfusion h9
    dsimp only; simp only [hn9, ↓reduceIte]
    cases h10 : Nat.beq k 10 with
    | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h10, ↓reduceIte]
    | false =>
      have hn10 : k ≠ 10 := by intro h; subst h; exact Bool.noConfusion h10
      dsimp only; simp only [hn10, ↓reduceIte]
      cases h11 : Nat.beq k 11 with
      | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h11, ↓reduceIte, pr_mul]
      | false =>
        have hn11 : k ≠ 11 := by intro h; subst h; exact Bool.noConfusion h11
        dsimp only; simp only [hn11, ↓reduceIte, minN_eq, pr_mul]

private def possibleF (mode bG bH bJ wG wH wg wh wC : Nat) : Bool :=
  match Nat.beq mode 3 with
  | true =>
    match Nat.ble bG wG with
    | false => false
    | true =>
      match Nat.ble bH wH with
      | false => false
      | true => Nat.ble bJ wH
  | false =>
    match Nat.beq mode 2 with
    | true =>
      match Nat.ble bG wg with
      | false => false
      | true =>
        match Nat.ble bH wh with
        | false => false
        | true => Nat.ble bJ wC
    | false =>
      match Nat.beq mode 1 with
      | true =>
        match Nat.ble bH wH with
        | false => false
        | true => Nat.ble bJ wC
      | false =>
        match Nat.ble bH wC with
        | false => false
        | true => Nat.ble bJ wC

private theorem ble_and_eq (a b c d : Nat) :
    (match Nat.ble a b with | false => false | true => Nat.ble c d) = decide (a ≤ b ∧ c ≤ d) := by
  cases h1 : Nat.ble a b with
  | false =>
    have hne : ¬(a ≤ b) := by intro h; rw [Nat.ble_eq.mpr h] at h1; exact Bool.noConfusion h1
    exact (decide_eq_false (fun hc => hne hc.1)).symm
  | true =>
    have hle1 : a ≤ b := Nat.ble_eq.mp h1
    cases h2 : Nat.ble c d with
    | false =>
      have hne : ¬(c ≤ d) := by intro h; rw [Nat.ble_eq.mpr h] at h2; exact Bool.noConfusion h2
      exact (decide_eq_false (fun hc => hne hc.2)).symm
    | true => exact (decide_eq_true ⟨hle1, Nat.ble_eq.mp h2⟩).symm

private theorem ble_and3_eq (a b c d e f : Nat) :
    (match Nat.ble a b with | false => false | true => match Nat.ble c d with | false => false | true => Nat.ble e f) =
    decide (a ≤ b ∧ c ≤ d ∧ e ≤ f) := by
  cases h1 : Nat.ble a b with
  | false =>
    have hne : ¬(a ≤ b) := by intro h; rw [Nat.ble_eq.mpr h] at h1; exact Bool.noConfusion h1
    exact (decide_eq_false (fun hc => hne hc.1)).symm
  | true =>
    have hle1 : a ≤ b := Nat.ble_eq.mp h1
    dsimp only; rw [ble_and_eq]
    cases h2 : decide (c ≤ d ∧ e ≤ f) with
    | false =>
      have hne : ¬(c ≤ d ∧ e ≤ f) := of_decide_eq_false h2
      exact (decide_eq_false (fun hc => hne hc.2)).symm
    | true => exact (decide_eq_true ⟨hle1, of_decide_eq_true h2⟩).symm

private theorem possibleF_eq (a : Bounds) (w : Span) :
    possibleF a.mode a.G a.H a.J w.G w.H w.g w.h w.C = a.possible w := by
  unfold possibleF Bounds.possible
  cases h3 : Nat.beq a.mode 3 with
  | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h3, ↓reduceIte, ble_and3_eq]
  | false =>
    have hn3 : a.mode ≠ 3 := by intro h; rw [h] at h3; exact Bool.noConfusion h3
    dsimp only; simp only [hn3, ↓reduceIte]
    cases h2 : Nat.beq a.mode 2 with
    | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h2, ↓reduceIte, ble_and3_eq]
    | false =>
      have hn2 : a.mode ≠ 2 := by intro h; rw [h] at h2; exact Bool.noConfusion h2
      dsimp only; simp only [hn2, ↓reduceIte]
      cases h1 : Nat.beq a.mode 1 with
      | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h1, ↓reduceIte, ble_and_eq]
      | false =>
        have hn1 : a.mode ≠ 1 := by intro h; rw [h] at h1; exact Bool.noConfusion h1
        dsimp only; simp only [hn1, ↓reduceIte, ble_and_eq]

private def earnedSumFast (time g h direct other jet front sz : Nat) : List Lot → Nat → Bool
  | [], acc => Nat.ble 10000000000000000 acc
  | a :: rest, acc =>
    match Nat.ble 10000000000000000 acc with
    | true => true
    | false =>
      match Nat.ble a.stop time with
      | true => earnedSumFast time g h direct other jet front sz rest acc
      | false =>
        let dt := Nat.sub a.stop time
        match Nat.beq a.steps 0 with
        | true =>
          let rt := match a.slot with | 0 => g | 1 => h | 2 => direct | _ => other
          match Nat.beq rt 0 with
          | true => earnedSumFast time g h direct other jet front sz rest acc
          | false =>
            earnedSumFast time g h direct other jet front sz rest
              (Nat.add acc (Nat.mul (Nat.div (Nat.mul a.weight dt) 100000000) rt))
        | false =>
          let on := match a.slot with | 0 => jet | 1 => front | _ => 0
          match Nat.beq on 0 with
          | true => earnedSumFast time g h direct other jet front sz rest acc
          | false =>
            let st := minN a.steps (Nat.div (Nat.sub (Nat.mul on (Nat.mul (Nat.add a.steps 1) dt)) 1) a.denom)
            match Nat.beq st 0 with
            | true => earnedSumFast time g h direct other jet front sz rest acc
            | false =>
              earnedSumFast time g h direct other jet front sz rest
                (Nat.add acc (Nat.div (Nat.mul (Nat.mul sz a.weight) st) a.steps))

private theorem earned_zero_of_stop_le (p : Price) (hi : Nat) (a : Lot) (h : a.stop ≤ p.time) :
    (p.quote hi).earned a = 0 := by
  unfold Quote.earned Quote.steps Price.quote
  dsimp only
  have hdt : a.stop - p.time = 0 := Nat.sub_eq_zero_of_le h
  rw [hdt]
  split
  · simp
  · simp

private theorem earnedSumFast_eq (p : Price) (hi : Nat) :
    ∀ lots acc,
      earnedSumFast p.time p.g p.h p.direct p.other p.jet p.front (p.size hi) lots acc =
      decide (10000000000000000 ≤ acc + (lots.map (p.quote hi).earned).sum)
  | [], acc => by
    unfold earnedSumFast
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, ble_eq_decide]
  | a :: rest, acc => by
    unfold earnedSumFast
    simp only [List.map_cons, List.sum_cons]
    cases hacc : Nat.ble 10000000000000000 acc with
    | true =>
      have hle : 10000000000000000 ≤ acc := Nat.ble_eq.mp hacc
      exact (decide_eq_true (Nat.le_trans hle (Nat.le_add_right acc _))).symm
    | false =>
      dsimp only
      cases hstop : Nat.ble a.stop p.time with
      | true =>
        dsimp only
        rw [earnedSumFast_eq p hi rest acc, earned_zero_of_stop_le p hi a (Nat.ble_eq.mp hstop), Nat.zero_add]
      | false =>
        dsimp only
        cases hs : Nat.beq a.steps 0 with
        | true =>
          have h0 : a.steps = 0 := Nat.eq_of_beq_eq_true hs
          have he : (p.quote hi).earned a =
              (a.weight * (a.stop - p.time) / 100000000) *
                (match a.slot with | 0 => p.g | 1 => p.h | 2 => p.direct | _ => p.other) := by
            unfold Quote.earned Price.quote; dsimp only; simp only [h0, ↓reduceIte]
          dsimp only
          cases hrt : Nat.beq (match a.slot with | 0 => p.g | 1 => p.h | 2 => p.direct | _ => p.other) 0 with
          | true =>
            have hrt0 := Nat.eq_of_beq_eq_true hrt
            dsimp only
            rw [earnedSumFast_eq p hi rest acc, he, hrt0, Nat.mul_zero, Nat.zero_add]
          | false =>
            dsimp only
            rw [earnedSumFast_eq p hi rest _, he]
            simp only [pr_add, pr_mul, pr_div, pr_sub, Nat.add_assoc]
        | false =>
          have h0 : a.steps ≠ 0 := by intro h; rw [h] at hs; exact Bool.noConfusion hs
          have he : (p.quote hi).earned a =
              p.size hi * a.weight *
                minN a.steps (Nat.div (Nat.sub (Nat.mul (match a.slot with | 0 => p.jet | 1 => p.front | _ => 0) (Nat.mul (Nat.add a.steps 1) (Nat.sub a.stop p.time))) 1) a.denom) / a.steps := by
            unfold Quote.earned Quote.steps Price.quote; dsimp only
            simp only [h0, ↓reduceIte, minN_eq, pr_mul, pr_div, pr_sub, pr_add]
          dsimp only
          cases hon : Nat.beq (match a.slot with | 0 => p.jet | 1 => p.front | _ => 0) 0 with
          | true =>
            have hon0 := Nat.eq_of_beq_eq_true hon
            dsimp only
            rw [earnedSumFast_eq p hi rest acc, he, hon0]
            simp only [pr_mul, pr_sub, pr_div, Nat.zero_mul, Nat.zero_sub, Nat.zero_div, minN_eq,
              Nat.min_eq_right (Nat.zero_le _), Nat.mul_zero, Nat.zero_add]
          | false =>
            dsimp only
            cases hst : Nat.beq (minN a.steps (Nat.div (Nat.sub (Nat.mul (match a.slot with | 0 => p.jet | 1 => p.front | _ => 0) (Nat.mul (Nat.add a.steps 1) (Nat.sub a.stop p.time))) 1) a.denom)) 0 with
            | true =>
              have hst0 := Nat.eq_of_beq_eq_true hst
              dsimp only
              rw [earnedSumFast_eq p hi rest acc, he, hst0, Nat.mul_zero, Nat.zero_div, Nat.zero_add]
            | false =>
              dsimp only
              rw [earnedSumFast_eq p hi rest _, he]
              simp only [pr_add, pr_mul, pr_div, Nat.add_assoc]

private def earnedFast (rate : Scheme) (hiV time q g h direct other jet front fee first second : Nat) : Bool :=
  let base := Nat.mul rate.main q
  match Nat.ble 10000000000000000 base with
  | true => true
  | false =>
    let sz := maxN (maxN (Nat.div 10000000000000000 fee) (Nat.div (Nat.mul q 100000000) hiV))
                   (maxN (Nat.div (Nat.mul g 100000000) first) (Nat.div (Nat.mul h 100000000) second))
    earnedSumFast time g h direct other jet front sz rate.lots base

private theorem earnedFast_eq (m : Sheet) (p : Price) :
    earnedFast m.rate (m.law.hi * 500000) p.time p.q p.g p.h p.direct p.other p.jet p.front p.fee p.first p.second =
    m.earned p := by
  unfold earnedFast Sheet.earned Quote.score
  dsimp only
  cases hb : Nat.ble 10000000000000000 (Nat.mul m.rate.main p.q) with
  | true =>
    have hle : 10000000000000000 ≤ m.rate.main * p.q := Nat.ble_eq.mp hb
    exact (decide_eq_true (Nat.le_trans hle (Nat.le_add_right _ _))).symm
  | false =>
    dsimp only
    have hsz :
        maxN (maxN (Nat.div 10000000000000000 p.fee) (Nat.div (Nat.mul p.q 100000000) (m.law.hi * 500000)))
             (maxN (Nat.div (Nat.mul p.g 100000000) p.first) (Nat.div (Nat.mul p.h 100000000) p.second)) =
        p.size m.law.hi := by
      unfold Price.size portion
      simp only [maxN_eq, pr_div, pr_mul]
    rw [hsz, earnedSumFast_eq]; rfl

private def lineF (base L r d : Nat) : Nat :=
  overF (timesF (Nat.mul base r) (recipF (Nat.mul L d))) d
private theorem lineF_eq (p : Tariff) (r d : Nat) : lineF p.tax.base p.tax.L r d = p.line r d := by
  unfold lineF Tariff.line; rw [overF_eq, timesF_eq, recipF_eq]; rfl

private def etaF (goal rectM slope10 relM r : Nat) : Nat :=
  cbvNN (Nat.add r 170000) fun y =>
    Nat.div (Nat.mul (Nat.mul y y) goal) (maxN rectM (Nat.add (Nat.mul slope10 y) relM))

private theorem etaF_eq (p : Tariff) (r : Nat) :
    etaF p.goal (p.rect * 1000000) (10 * p.slope) (1000000 * p.rel) r = p.eta r := by
  unfold etaF Tariff.eta; rw [cbvNN_eq, maxN_eq]; rfl

private def cartF (base L C r : Nat) : Nat :=
  cbvNN (match Nat.ble 4000000 r with
    | true =>
      match Nat.ble C 2000000000 with
      | true => Nat.div (Nat.add (Nat.mul 100 C) 100) 101
      | false => C
    | false => C) fun t =>
    lineF base L r (overUpF t r)

private theorem cartF_eq (p : Tariff) (r : Nat) :
    cartF p.tax.base p.tax.L p.tax.C r = p.cart r := by
  unfold cartF Tariff.cart
  rw [cbvNN_eq]
  have ht :
      (match Nat.ble 4000000 r with
       | true =>
         match Nat.ble p.tax.C 2000000000 with
         | true => Nat.div (Nat.add (Nat.mul 100 p.tax.C) 100) 101
         | false => p.tax.C
       | false => p.tax.C) =
      (if 4000000 ≤ r ∧ p.tax.C ≤ 2000000000 then (100 * p.tax.C + 100) / 101 else p.tax.C) := by
    cases h1 : Nat.ble 4000000 r with
    | false =>
      have hne : ¬(4000000 ≤ r) := by intro h; rw [Nat.ble_eq.mpr h] at h1; exact Bool.noConfusion h1
      dsimp only; simp only [hne, false_and, ↓reduceIte]
    | true =>
      have hle1 : 4000000 ≤ r := Nat.ble_eq.mp h1
      cases h2 : Nat.ble p.tax.C 2000000000 with
      | false =>
        have hne : ¬(p.tax.C ≤ 2000000000) := by intro h; rw [Nat.ble_eq.mpr h] at h2; exact Bool.noConfusion h2
        dsimp only; simp only [hle1, hne, and_false, ↓reduceIte]
      | true =>
        have hle2 : p.tax.C ≤ 2000000000 := Nat.ble_eq.mp h2
        dsimp only; simp only [hle1, hle2, and_self, ↓reduceIte, pr_div, pr_add, pr_mul]
  rw [ht, lineF_eq, overUpF_eq]

private def payF (base L C goal rectM slope10 relM r n : Nat) : Nat :=
  match Nat.beq r 0 with
  | true => 0
  | false => minN (etaF goal rectM slope10 relM r) (maxN (cartF base L C r) n)

private theorem payF_eq (p : Tariff) (r n : Nat) :
    payF p.tax.base p.tax.L p.tax.C p.goal (p.rect * 1000000) (10 * p.slope) (1000000 * p.rel) r n =
    p.pay r n := by
  unfold payF Tariff.pay
  cases h : Nat.beq r 0 with
  | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h, ↓reduceIte]
  | false =>
    have hne : r ≠ 0 := by intro h0; subst h0; exact Bool.noConfusion h
    dsimp only; simp only [hne, ↓reduceIte, minN_eq, maxN_eq, etaF_eq, cartF_eq]

private def projectF (base L C goal rectM slope10 relM r d cap : Nat) : Nat :=
  payF base L C goal rectM slope10 relM r
    (minN (lineF base L r (timesUpF 101000000 d)) (overF (Nat.mul base r) (Nat.mul 8 cap)))

private theorem projectF_eq (p : Tariff) (r d cap : Nat) :
    projectF p.tax.base p.tax.L p.tax.C p.goal (p.rect * 1000000) (10 * p.slope) (1000000 * p.rel) r d cap =
    p.project r d cap := by
  unfold projectF Tariff.project
  rw [payF_eq, minN_eq, lineF_eq, timesUpF_eq, overF_eq]; rfl

private def invF (d r v : Nat) : Nat :=
  match Nat.beq r 0 with
  | true => jetDegF d
  | false =>
    cbvNN (Nat.div (Nat.add (Nat.add 100000000 v) 1) 2) fun z =>
    cbvNN (timesUpF 182300000 d) fun t =>
      maxN (maxN (jetDegF d) (overUpF 200000000 r))
        (maxN (Nat.add t (overUpF 100000000 r)) (Nat.add (overUpF t z) (overUpF z r)))

private theorem invF_eq (d r v : Nat) : invF d r v = Tariff.inv d r v := by
  unfold invF Tariff.inv
  cases h : Nat.beq r 0 with
  | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h, ↓reduceIte, jetDegF_eq]
  | false =>
    have hne : r ≠ 0 := by intro h0; subst h0; exact Bool.noConfusion h
    dsimp only; simp only [hne, ↓reduceIte]
    rw [cbvNN_eq, cbvNN_eq, maxN_eq, maxN_eq, maxN_eq, jetDegF_eq, timesUpF_eq, overUpF_eq, overUpF_eq, overUpF_eq, overUpF_eq]; rfl

private def stripChargeF (C A U az atick r root : Nat) : Nat :=
  match Nat.ble (Nat.mul (Nat.mul az C) C) (Nat.mul (Nat.mul A r) r) with
  | true =>
    Nat.div (Nat.sub (Nat.add (Nat.div (Nat.mul (Nat.mul A r) r) C) (Nat.mul az (Nat.sub C (Nat.mul r atick)))) (Nat.mul U r)) 100000000
  | false =>
    Nat.div (Nat.mul (Nat.sub (Nat.sub root (Nat.mul az atick)) U) r) 100000000

private theorem stripChargeF_eq (p : Tariff) (a : Bounds) (r i root : Nat) :
    stripChargeF p.tax.C (p.tax.A i) (p.tax.U i) a.z a.tick r root = p.stripCharge a r i root := by
  unfold stripChargeF Tariff.stripCharge
  dsimp only
  cases h : Nat.ble (Nat.mul (Nat.mul a.z p.tax.C) p.tax.C) (Nat.mul (Nat.mul (p.tax.A i) r) r) with
  | true =>
    have hle : a.z * p.tax.C * p.tax.C ≤ p.tax.A i * r * r := Nat.ble_eq.mp h
    dsimp only; simp only [hle, ↓reduceIte]; rfl
  | false =>
    have hne : ¬(a.z * p.tax.C * p.tax.C ≤ p.tax.A i * r * r) := by
      intro hle; simp only [pr_mul] at h; rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
    dsimp only; simp only [hne, ↓reduceIte]; rfl

private def directEarnedF (rate : Scheme) (hiV s_tax tj wG wH wg wh k l u cap top q : Nat) : Bool :=
  cbvNB (perDegF l u cap top) fun a =>
  cbvNB (maxN (Nat.add (Nat.div a 2) u) (timesF s_tax q)) fun b =>
  let k9 := Nat.beq k 9
  let jet := match k9 with | true => false | false => !(Nat.beq k 11)
  let gVal := match jet with | true => a | false => 0
  let hVal := match k9 with | true => 0 | false => b
  let jetVal := match jet with | true => (match Nat.ble 1 a with | true => l | false => 0) | false => 0
  let frontVal := match k9 with | true => 0 | false => (match Nat.ble 1 b with | true => Nat.div l 2 | false => 0)
  let firstVal := match Nat.beq k 10 with | true => wg | false => wG
  let secondVal := match Nat.beq k 10 with | true => wh | false => wH
  earnedFast rate hiV tj q gVal hVal b (Nat.div a 2) jetVal frontVal 25100000000 firstVal secondVal

private theorem directEarnedF_eq (m : Sheet) (w : Span) (k l u cap top q : Nat) :
    directEarnedF m.rate (m.law.hi * 500000) m.law.tax.s w.time w.G w.H w.g w.h k l u cap top q =
    m.earned (m.law.direct w k l u cap top q) := by
  unfold directEarnedF
  rw [← earnedFast_eq]
  unfold Tariff.direct
  dsimp only
  rw [cbvNB_eq, perDegF_eq, cbvNB_eq, maxN_eq, timesF_eq, pr_add, pr_div]
  suffices ∀ (a b : Nat),
      earnedFast m.rate (m.law.hi * 500000) w.time q
        (match (match Nat.beq k 9 with | true => false | false => !(Nat.beq k 11)) with | true => a | false => 0)
        (match Nat.beq k 9 with | true => 0 | false => b) b (Nat.div a 2)
        (match (match Nat.beq k 9 with | true => false | false => !(Nat.beq k 11)) with | true => (match Nat.ble 1 a with | true => l | false => 0) | false => 0)
        (match Nat.beq k 9 with | true => 0 | false => (match Nat.ble 1 b with | true => Nat.div l 2 | false => 0))
        25100000000
        (match Nat.beq k 10 with | true => w.g | false => w.G)
        (match Nat.beq k 10 with | true => w.h | false => w.H) =
      earnedFast m.rate (m.law.hi * 500000) w.time q
        (if k ≠ 9 ∧ k ≠ 11 then a else 0) (if k = 9 then 0 else b) b (a / 2)
        (if (k ≠ 9 ∧ k ≠ 11) ∧ 0 < a then l else 0) (if k ≠ 9 ∧ 0 < b then l / 2 else 0)
        (251 * unit) (if k = 10 then w.g else w.G) (if k = 10 then w.h else w.H) by
    exact this _ _
  intro a b
  have h1 : (match Nat.beq k 9 with | true => false | false => !(Nat.beq k 11)) = decide (k ≠ 9 ∧ k ≠ 11) := by
    cases h9 : Nat.beq k 9 with
    | true =>
      have hk : k = 9 := Nat.eq_of_beq_eq_true h9
      exact (decide_eq_false (by omega)).symm
    | false =>
      have hn9 : k ≠ 9 := by intro h; subst h; exact Bool.noConfusion h9
      cases h11 : Nat.beq k 11 with
      | true =>
        have hk : k = 11 := Nat.eq_of_beq_eq_true h11
        exact (decide_eq_false (by omega)).symm
      | false =>
        have hn11 : k ≠ 11 := by intro h; subst h; exact Bool.noConfusion h11
        exact (decide_eq_true ⟨hn9, hn11⟩).symm
  have h9e : Nat.beq k 9 = decide (k = 9) := by
    cases h9 : Nat.beq k 9 with
    | true => exact (decide_eq_true (Nat.eq_of_beq_eq_true h9)).symm
    | false =>
      have hn9 : k ≠ 9 := by intro h; subst h; exact Bool.noConfusion h9
      exact (decide_eq_false hn9).symm
  have h10e : Nat.beq k 10 = decide (k = 10) := by
    cases h10 : Nat.beq k 10 with
    | true => exact (decide_eq_true (Nat.eq_of_beq_eq_true h10)).symm
    | false =>
      have hn10 : k ≠ 10 := by intro h; subst h; exact Bool.noConfusion h10
      exact (decide_eq_false hn10).symm
  have ha0 : Nat.ble 1 a = decide (0 < a) := by
    cases h : Nat.ble 1 a with
    | true => have := Nat.ble_eq.mp h; exact (decide_eq_true (by omega)).symm
    | false =>
      have hne : ¬(1 ≤ a) := by intro h1; rw [Nat.ble_eq.mpr h1] at h; exact Bool.noConfusion h
      exact (decide_eq_false (by omega)).symm
  have hb0 : Nat.ble 1 b = decide (0 < b) := by
    cases h : Nat.ble 1 b with
    | true => have := Nat.ble_eq.mp h; exact (decide_eq_true (by omega)).symm
    | false =>
      have hne : ¬(1 ≤ b) := by intro h1; rw [Nat.ble_eq.mpr h1] at h; exact Bool.noConfusion h
      exact (decide_eq_false (by omega)).symm
  have hfee : (25100000000 : Nat) = 251 * unit := by decide
  have hg : (match (match Nat.beq k 9 with | true => false | false => !(Nat.beq k 11)) with | true => a | false => 0) =
      (if k ≠ 9 ∧ k ≠ 11 then a else 0) := by
    rw [h1]; cases hc : decide (k ≠ 9 ∧ k ≠ 11) with
    | true => simp [of_decide_eq_true hc]
    | false => simp [of_decide_eq_false hc]
  have hh : (match Nat.beq k 9 with | true => 0 | false => b) = (if k = 9 then 0 else b) := by
    rw [h9e]; cases hc : decide (k = 9) with
    | true => simp [of_decide_eq_true hc]
    | false => simp [of_decide_eq_false hc]
  have hjet : (match (match Nat.beq k 9 with | true => false | false => !(Nat.beq k 11)) with
      | true => (match Nat.ble 1 a with | true => l | false => 0) | false => 0) =
      (if (k ≠ 9 ∧ k ≠ 11) ∧ 0 < a then l else 0) := by
    rw [h1, ha0]
    cases hc1 : decide (k ≠ 9 ∧ k ≠ 11) with
    | false => simp [of_decide_eq_false hc1]
    | true =>
      cases hc2 : decide (0 < a) with
      | true => simp [of_decide_eq_true hc1, of_decide_eq_true hc2]
      | false => simp [of_decide_eq_true hc1, of_decide_eq_false hc2]
  have hfront : (match Nat.beq k 9 with
      | true => 0 | false => (match Nat.ble 1 b with | true => Nat.div l 2 | false => 0)) =
      (if k ≠ 9 ∧ 0 < b then l / 2 else 0) := by
    rw [h9e, hb0]
    cases hc1 : decide (k = 9) with
    | true => simp [of_decide_eq_true hc1]
    | false =>
      have hn9 : k ≠ 9 := of_decide_eq_false hc1
      cases hc2 : decide (0 < b) with
      | true => simp [hn9, of_decide_eq_true hc2, pr_div]
      | false => simp [hn9, of_decide_eq_false hc2]
  have hf1 : (match Nat.beq k 10 with | true => w.g | false => w.G) = (if k = 10 then w.g else w.G) := by
    rw [h10e]; cases hc : decide (k = 10) with
    | true => simp [of_decide_eq_true hc]
    | false => simp [of_decide_eq_false hc]
  have hf2 : (match Nat.beq k 10 with | true => w.h | false => w.H) = (if k = 10 then w.h else w.H) := by
    rw [h10e]; cases hc : decide (k = 10) with
    | true => simp [of_decide_eq_true hc]
    | false => simp [of_decide_eq_false hc]
  rw [hg, hh, hjet, hfront, hf1, hf2, hfee, pr_div]

private def fixedEarnedF (m : Sheet) (hiV rectM slope10 relM tj wr wG wH wC k : Nat) : Bool :=
  let f := m.law.tax
  cbvNB (payF f.base f.L f.C m.law.goal rectM slope10 relM wr 0) fun q =>
  match Nat.beq k 1 with
  | true =>
    cbvNB (overF 100000000 (maxN 6000000 (timesUpF f.proper (Nat.add wC 3500000000)))) fun proper =>
      earnedFast m.rate hiV tj q 0 0 proper 0 0 0 25100000000 0 0
  | false =>
    match Nat.beq k 2 with
    | true =>
      earnedFast m.rate hiV tj q 0 0 0 3300330033 0 0 25100000000 0 0
    | false =>
      cbvNB (Nat.add (maxN wG wH) 3800000000) fun x =>
      cbvNB (overF 100000000 (timesUpF f.curve (timesUpF x x))) fun u =>
        earnedFast m.rate hiV tj q 0 u u 0 0 0 25100000000 0 wH

private theorem fixedEarnedF_eq (m : Sheet) (w : Span) (k : Nat) :
    fixedEarnedF m (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
      w.time w.r w.G w.H w.C k =
    m.earned (m.law.fixed k w) := by
  unfold fixedEarnedF Tariff.fixed
  dsimp only
  rw [cbvNB_eq, payF_eq]
  cases h1 : Nat.beq k 1 with
  | true =>
    have hk : k = 1 := Nat.eq_of_beq_eq_true h1
    dsimp only; simp only [hk, ↓reduceIte]
    rw [← earnedFast_eq]
    rw [cbvNB_eq, overF_eq, maxN_eq, timesUpF_eq, pr_add, pr_c35, pr_c251]; rfl
  | false =>
    have hk1 : k ≠ 1 := by intro h; subst h; exact Bool.noConfusion h1
    dsimp only; simp only [hk1, ↓reduceIte]
    cases h2 : Nat.beq k 2 with
    | true =>
      have hk : k = 2 := Nat.eq_of_beq_eq_true h2
      dsimp only; simp only [hk, ↓reduceIte]
      rw [← earnedFast_eq, pr_c303, pr_c251]
    | false =>
      have hk2 : k ≠ 2 := by intro h; subst h; exact Bool.noConfusion h2
      dsimp only; simp only [hk2, ↓reduceIte]
      rw [← earnedFast_eq]
      rw [cbvNB_eq, maxN_eq, pr_add, pr_c38, cbvNB_eq, overF_eq, timesUpF_eq, timesUpF_eq, pr_c251]; rfl

private def axisLeafF (m : Sheet) (hiV rectM slope10 relM A0 U0 lossCond : Nat)
    (tj wr wG wH wg wh wC ptag v : Nat) : Bool :=
  let b := m.book ptag
  match possibleF b.mode b.G b.H b.J wG wH wg wh wC with
  | false => true
  | true =>
    let f := m.law.tax
    let C := f.C
    cbvNB (Nat.mod v 16) fun i =>
    cbvNB (Nat.div v 16) fun rt =>
    let legOK : Bool :=
      match Nat.beq i 0 with
      | true => Nat.beq rt 0
      | false =>
        match Nat.ble i 10 with
        | false => false
        | true =>
          cbvNB (Nat.mul 4 b.z) fun z4 =>
          match Nat.ble (Nat.mul b.first b.first) (Nat.mul z4 A0) with
          | false => false
          | true =>
            cbvNB (f.A i) fun Ai =>
            match Nat.ble (Nat.mul rt rt) (Nat.mul z4 Ai) with
            | false => false
            | true => Nat.ble (Nat.mul wr b.tick) C
    match legOK with
    | false => false
    | true =>
      cbvNB (match Nat.beq b.z 0 with
        | true => 0
        | false =>
          cbvNN (timesF b.root wr) fun t =>
          cbvNN (match Nat.ble (Nat.mul (Nat.mul b.z C) C) (Nat.mul (Nat.mul 5215200000000 wr) wr) with
            | true =>
              match Nat.ble (Nat.mul 28 wr) C with
              | true => maxN t (Nat.add (overF (timesF (Nat.mul 52152 wr) wr) C) (timesF b.z (Nat.sub C (Nat.mul 28 wr))))
              | false => t
            | false => t) fun bv =>
          cbvNN (match Nat.beq lossCond 1 with
            | true => minN f.loss (Nat.sub 2090000000 (Nat.mul 280 wr))
            | false => f.loss) fun u =>
          cbvNN (match Nat.beq i 0 with
            | true => 0
            | false => minN (stripChargeF C A0 U0 b.z b.tick wr b.first)
                            (stripChargeF C (f.A i) (f.U i) b.z b.tick wr rt)) fun y =>
            timesF f.axis (maxN y (Nat.sub bv (timesUpF u wr)))) fun amount =>
      cbvNB (payF f.base f.L C m.law.goal rectM slope10 relM wr amount) fun q =>
      cbvNB (maxN b.g (overF (timesF b.G q) hiV)) fun g =>
      cbvNB (maxN (maxN b.h (overF (timesF b.H q) hiV)) (timesF f.s q)) fun h =>
      cbvNB (maxN b.j (overF (timesF b.J q) hiV)) fun j =>
      let m2 := Nat.ble 2 b.mode
      let m0 := Nat.beq b.mode 0
      let me2 := Nat.beq b.mode 2
      earnedFast m.rate hiV tj q
        (match m2 with | true => g | false => 0)
        (match m0 with | true => 0 | false => h)
        h j
        (match m2 with | true => b.G | false => 0)
        (match m0 with | true => 0 | false => b.H)
        b.fee
        (match me2 with | true => wg | false => wG)
        (match me2 with | true => wh | false => wH)

private theorem axisLeg_eq (A : Nat → Nat) (C wr : Nat) (b : Bounds) (v : Nat) :
    (match Nat.beq (Nat.mod v 16) 0 with
     | true => Nat.beq (Nat.div v 16) 0
     | false =>
       match Nat.ble (Nat.mod v 16) 10 with
       | false => false
       | true =>
         cbvNB (Nat.mul 4 b.z) fun z4 =>
         match Nat.ble (Nat.mul b.first b.first) (Nat.mul z4 (A 0)) with
         | false => false
         | true =>
           cbvNB (A (Nat.mod v 16)) fun Ai =>
           match Nat.ble (Nat.mul (Nat.div v 16) (Nat.div v 16)) (Nat.mul z4 Ai) with
           | false => false
           | true => Nat.ble (Nat.mul wr b.tick) C) =
    decide ((v % 16 = 0 ∧ v / 16 = 0) ∨
      (0 < v % 16 ∧ v % 16 ≤ 10 ∧
       b.first ^ 2 ≤ 4 * A 0 * b.z ∧ (v / 16) ^ 2 ≤ 4 * A (v % 16) * b.z ∧
       wr * b.tick ≤ C)) := by
  cases hi0 : Nat.beq (Nat.mod v 16) 0 with
  | true =>
    have h0 : v % 16 = 0 := Nat.eq_of_beq_eq_true hi0
    dsimp only
    cases hr0 : Nat.beq (Nat.div v 16) 0 with
    | true =>
      have hr : v / 16 = 0 := Nat.eq_of_beq_eq_true hr0
      exact (decide_eq_true (Or.inl ⟨h0, hr⟩)).symm
    | false =>
      have hr : v / 16 ≠ 0 := by intro h; rw [pr_div, h] at hr0; exact Bool.noConfusion hr0
      exact (decide_eq_false (by intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩; exact hr h; omega)).symm
  | false =>
    have hi : v % 16 ≠ 0 := by intro h; rw [pr_mod, h] at hi0; exact Bool.noConfusion hi0
    dsimp only
    cases hle10 : Nat.ble (Nat.mod v 16) 10 with
    | false =>
      have hgt : ¬(v % 16 ≤ 10) := by intro h; rw [pr_mod, Nat.ble_eq.mpr h] at hle10; exact Bool.noConfusion hle10
      exact (decide_eq_false (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h, _⟩; exact hi h; exact hgt h)).symm
    | true =>
      have h10 : v % 16 ≤ 10 := Nat.ble_eq.mp hle10
      dsimp only; rw [cbvNB_eq]
      have hsq1 : Nat.mul b.first b.first = b.first ^ 2 := (pr_pow2 b.first).symm
      have hmul1 : Nat.mul (Nat.mul 4 b.z) (A 0) = 4 * A 0 * b.z := by simp only [pr_mul]; ac_rfl
      cases hf1 : Nat.ble (Nat.mul b.first b.first) (Nat.mul (Nat.mul 4 b.z) (A 0)) with
      | false =>
        have hne : ¬(b.first ^ 2 ≤ 4 * A 0 * b.z) := by
          intro h; rw [← hsq1, ← hmul1] at h; rw [Nat.ble_eq.mpr h] at hf1; exact Bool.noConfusion hf1
        exact (decide_eq_false (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, _, h, _⟩; exact hi h; exact hne h)).symm
      | true =>
        have hf1' : b.first ^ 2 ≤ 4 * A 0 * b.z := by rw [← hsq1, ← hmul1]; exact Nat.ble_eq.mp hf1
        dsimp only; rw [cbvNB_eq]
        have hsq2 : Nat.mul (Nat.div v 16) (Nat.div v 16) = (v / 16) ^ 2 := (pr_pow2 (v / 16)).symm
        have hmul2 : Nat.mul (Nat.mul 4 b.z) (A (Nat.mod v 16)) = 4 * A (v % 16) * b.z := by
          simp only [pr_mul, pr_mod]; ac_rfl
        cases hf2 : Nat.ble (Nat.mul (Nat.div v 16) (Nat.div v 16)) (Nat.mul (Nat.mul 4 b.z) (A (Nat.mod v 16))) with
        | false =>
          have hne : ¬((v / 16) ^ 2 ≤ 4 * A (v % 16) * b.z) := by
            intro h; rw [← hsq2, ← hmul2] at h; rw [Nat.ble_eq.mpr h] at hf2; exact Bool.noConfusion hf2
          exact (decide_eq_false (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, _, _, h, _⟩; exact hi h; exact hne h)).symm
        | true =>
          have hf2' : (v / 16) ^ 2 ≤ 4 * A (v % 16) * b.z := by rw [← hsq2, ← hmul2]; exact Nat.ble_eq.mp hf2
          dsimp only
          cases hf3 : Nat.ble (Nat.mul wr b.tick) C with
          | false =>
            have hne : ¬(wr * b.tick ≤ C) := by intro h; rw [pr_mul, Nat.ble_eq.mpr h] at hf3; exact Bool.noConfusion hf3
            exact (decide_eq_false (by intro hc; rcases hc with ⟨h, _⟩ | ⟨_, _, _, _, h⟩; exact hi h; exact hne h)).symm
          | true =>
            have hf3' : wr * b.tick ≤ C := Nat.ble_eq.mp hf3
            exact (decide_eq_true (Or.inr ⟨Nat.pos_of_ne_zero hi, h10, hf1', hf2', hf3'⟩)).symm

private theorem axisAmount_eq (p : Tariff) (b : Bounds) (wr i rt : Nat) :
    (match Nat.beq b.z 0 with
     | true => 0
     | false =>
       cbvNN (timesF b.root wr) fun t =>
       cbvNN (match Nat.ble (Nat.mul (Nat.mul b.z p.tax.C) p.tax.C) (Nat.mul (Nat.mul 5215200000000 wr) wr) with
         | true =>
           match Nat.ble (Nat.mul 28 wr) p.tax.C with
           | true => maxN t (Nat.add (overF (timesF (Nat.mul 52152 wr) wr) p.tax.C) (timesF b.z (Nat.sub p.tax.C (Nat.mul 28 wr))))
           | false => t
         | false => t) fun bv =>
       cbvNN (match Nat.beq (if p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000 then 1 else 0) 1 with
         | true => minN p.tax.loss (Nat.sub 2090000000 (Nat.mul 280 wr))
         | false => p.tax.loss) fun u =>
       cbvNN (match Nat.beq i 0 with
         | true => 0
         | false => minN (stripChargeF p.tax.C (p.tax.A 0) (p.tax.U 0) b.z b.tick wr b.first)
                         (stripChargeF p.tax.C (p.tax.A i) (p.tax.U i) b.z b.tick wr rt)) fun yv =>
         timesF p.tax.axis (maxN yv (Nat.sub bv (timesUpF u wr)))) =
    (if b.z = 0 then 0 else times p.tax.axis
      (max (if i = 0 then 0 else min (p.stripCharge b wr 0 b.first) (p.stripCharge b wr i rt))
        ((if b.z * p.tax.C * p.tax.C ≤ 52152 * wr * wr * unit ∧ 28 * wr ≤ p.tax.C then
            max (times b.root wr) («over» (times (52152 * wr) wr) p.tax.C + times b.z (p.tax.C - 28 * wr))
          else times b.root wr) -
          timesUp (if p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000 then min p.tax.loss (2090000000 - 280 * wr) else p.tax.loss) wr))) := by
  cases hz0 : Nat.beq b.z 0 with
  | true => dsimp only; simp only [Nat.eq_of_beq_eq_true hz0, ↓reduceIte]
  | false =>
    have hzn : b.z ≠ 0 := by intro h; rw [h] at hz0; exact Bool.noConfusion hz0
    dsimp only; simp only [hzn, ↓reduceIte]
    rw [cbvNN_eq, timesF_eq, cbvNN_eq, cbvNN_eq, cbvNN_eq, timesF_eq, maxN_eq, pr_sub, timesUpF_eq]
    congr 1; congr 1
    · cases hi0 : Nat.beq i 0 with
      | true => dsimp only; simp only [Nat.eq_of_beq_eq_true hi0, ↓reduceIte]
      | false =>
        have hi : i ≠ 0 := by intro h; rw [h] at hi0; exact Bool.noConfusion hi0
        dsimp only; simp only [hi, ↓reduceIte, minN_eq, stripChargeF_eq]
    · congr 1
      · have h52 : Nat.mul (Nat.mul 5215200000000 wr) wr = 52152 * wr * wr * unit := by
          simp only [pr_mul]; rw [← pr_52152]; ac_rfl
        cases hb1 : Nat.ble (Nat.mul (Nat.mul b.z p.tax.C) p.tax.C) (Nat.mul (Nat.mul 5215200000000 wr) wr) with
        | false =>
          have hne : ¬(b.z * p.tax.C * p.tax.C ≤ 52152 * wr * wr * unit) := by
            intro h; rw [← h52] at h; simp only [pr_mul] at hb1 h; rw [Nat.ble_eq.mpr h] at hb1; exact Bool.noConfusion hb1
          dsimp only; simp only [hne, false_and, ↓reduceIte]
        | true =>
          have hle1 : b.z * p.tax.C * p.tax.C ≤ 52152 * wr * wr * unit := by rw [← h52]; exact Nat.ble_eq.mp hb1
          cases hb2 : Nat.ble (Nat.mul 28 wr) p.tax.C with
          | false =>
            have hne : ¬(28 * wr ≤ p.tax.C) := by intro h; rw [pr_mul, Nat.ble_eq.mpr h] at hb2; exact Bool.noConfusion hb2
            dsimp only; simp only [hle1, hne, and_false, ↓reduceIte]
          | true =>
            have hle2 : 28 * wr ≤ p.tax.C := Nat.ble_eq.mp hb2
            dsimp only; simp only [hle1, hle2, and_self, ↓reduceIte, maxN_eq, overF_eq, timesF_eq, pr_add, pr_sub, pr_mul]
      · congr 1
        by_cases hlc : p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000
        · simp only [hlc, and_self, ↓reduceIte, minN_eq, pr_sub, pr_mul]
        · simp only [hlc, ↓reduceIte]

private theorem axisLeafF_eq (m : Sheet) (p : Part) (k v y : Nat) (hk1 : ¬(k ≤ 3)) (hk2 : k < 9) :
    let w := m.window p
    let lossCond := if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0
    axisLeafF m (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
      (m.law.tax.A 0) (m.law.tax.U 0) lossCond w.time w.r w.G w.H w.g w.h w.C p.tag v =
    m.leaf p k v y := by
  dsimp only
  unfold axisLeafF Sheet.leaf Sheet.vacant Sheet.legal Sheet.ticket
  simp only [hk1, hk2, ↓reduceIte]
  rw [possibleF_eq]
  cases hpos : (m.book p.tag).possible (m.window p) with
  | false => rfl
  | true =>
    dsimp only; simp only [Bool.not_true, Bool.false_or]
    rw [cbvNB_eq, cbvNB_eq]
    rw [axisLeg_eq]
    cases decide ((v % 16 = 0 ∧ v / 16 = 0) ∨
      (0 < v % 16 ∧ v % 16 ≤ 10 ∧
       (m.book p.tag).first ^ 2 ≤ 4 * m.law.tax.A 0 * (m.book p.tag).z ∧
       (v / 16) ^ 2 ≤ 4 * m.law.tax.A (v % 16) * (m.book p.tag).z ∧
       (m.window p).r * (m.book p.tag).tick ≤ m.law.tax.C)) with
    | false => rfl
    | true =>
      dsimp only; simp only [Bool.true_and]
      rw [← earnedFast_eq]
      unfold Tariff.axisPrice
      dsimp only
      rw [cbvNB_eq, pr_mod, pr_div, axisAmount_eq]
      rw [cbvNB_eq, payF_eq]
      rw [cbvNB_eq, maxN_eq, overF_eq, timesF_eq]
      rw [cbvNB_eq, maxN_eq, maxN_eq, overF_eq, timesF_eq, timesF_eq]
      rw [cbvNB_eq, maxN_eq, overF_eq, timesF_eq]
      suffices ∀ (q g h j : Nat),
          earnedFast m.rate (m.law.hi * 500000) (m.window p).time q
            (match Nat.ble 2 (m.book p.tag).mode with | true => g | false => 0)
            (match Nat.beq (m.book p.tag).mode 0 with | true => 0 | false => h) h j
            (match Nat.ble 2 (m.book p.tag).mode with | true => (m.book p.tag).G | false => 0)
            (match Nat.beq (m.book p.tag).mode 0 with | true => 0 | false => (m.book p.tag).H)
            (m.book p.tag).fee
            (match Nat.beq (m.book p.tag).mode 2 with | true => (m.window p).g | false => (m.window p).G)
            (match Nat.beq (m.book p.tag).mode 2 with | true => (m.window p).h | false => (m.window p).H) =
          earnedFast m.rate (m.law.hi * 500000) (m.window p).time q
            (if 2 ≤ (m.book p.tag).mode then g else 0)
            (if (m.book p.tag).mode = 0 then 0 else h) h j
            (if 2 ≤ (m.book p.tag).mode then (m.book p.tag).G else 0)
            (if (m.book p.tag).mode = 0 then 0 else (m.book p.tag).H)
            (m.book p.tag).fee
            (if (m.book p.tag).mode = 2 then (m.window p).g else (m.window p).G)
            (if (m.book p.tag).mode = 2 then (m.window p).h else (m.window p).H) by
        exact this _ _ _ _
      intro q g h j
      have hm2 : Nat.ble 2 (m.book p.tag).mode = decide (2 ≤ (m.book p.tag).mode) := by
        cases hc : Nat.ble 2 (m.book p.tag).mode with
        | true => exact (decide_eq_true (Nat.ble_eq.mp hc)).symm
        | false =>
          have hne : ¬(2 ≤ (m.book p.tag).mode) := by intro h1; rw [Nat.ble_eq.mpr h1] at hc; exact Bool.noConfusion hc
          exact (decide_eq_false hne).symm
      have hm0 : Nat.beq (m.book p.tag).mode 0 = decide ((m.book p.tag).mode = 0) := by
        cases hc : Nat.beq (m.book p.tag).mode 0 with
        | true => exact (decide_eq_true (Nat.eq_of_beq_eq_true hc)).symm
        | false =>
          have hne : (m.book p.tag).mode ≠ 0 := by intro h1; rw [h1] at hc; exact Bool.noConfusion hc
          exact (decide_eq_false hne).symm
      have hme2 : Nat.beq (m.book p.tag).mode 2 = decide ((m.book p.tag).mode = 2) := by
        cases hc : Nat.beq (m.book p.tag).mode 2 with
        | true => exact (decide_eq_true (Nat.eq_of_beq_eq_true hc)).symm
        | false =>
          have hne : (m.book p.tag).mode ≠ 2 := by intro h1; rw [h1] at hc; exact Bool.noConfusion hc
          exact (decide_eq_false hne).symm
      have h1g : (match Nat.ble 2 (m.book p.tag).mode with | true => g | false => 0) =
          (if 2 ≤ (m.book p.tag).mode then g else 0) := by
        rw [hm2]; cases hc : decide (2 ≤ (m.book p.tag).mode) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      have h1h : (match Nat.beq (m.book p.tag).mode 0 with | true => 0 | false => h) =
          (if (m.book p.tag).mode = 0 then 0 else h) := by
        rw [hm0]; cases hc : decide ((m.book p.tag).mode = 0) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      have h1G : (match Nat.ble 2 (m.book p.tag).mode with | true => (m.book p.tag).G | false => 0) =
          (if 2 ≤ (m.book p.tag).mode then (m.book p.tag).G else 0) := by
        rw [hm2]; cases hc : decide (2 ≤ (m.book p.tag).mode) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      have h1H : (match Nat.beq (m.book p.tag).mode 0 with | true => 0 | false => (m.book p.tag).H) =
          (if (m.book p.tag).mode = 0 then 0 else (m.book p.tag).H) := by
        rw [hm0]; cases hc : decide ((m.book p.tag).mode = 0) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      have h1wg : (match Nat.beq (m.book p.tag).mode 2 with | true => (m.window p).g | false => (m.window p).G) =
          (if (m.book p.tag).mode = 2 then (m.window p).g else (m.window p).G) := by
        rw [hme2]; cases hc : decide ((m.book p.tag).mode = 2) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      have h1wh : (match Nat.beq (m.book p.tag).mode 2 with | true => (m.window p).h | false => (m.window p).H) =
          (if (m.book p.tag).mode = 2 then (m.window p).h else (m.window p).H) := by
        rw [hme2]; cases hc : decide ((m.book p.tag).mode = 2) with
        | true => simp [of_decide_eq_true hc]
        | false => simp [of_decide_eq_false hc]
      rw [h1g, h1h, h1G, h1H, h1wg, h1wh]

private def curveRootsF (k u t v y n x : Nat) : Bool :=
  match Nat.ble 13 k with
  | false => true
  | true =>
    match Nat.ble (Nat.mul (Nat.add u t) u) (Nat.mul v v) with
    | false => false
    | true =>
      match Nat.beq k 14 with
      | false => true
      | true =>
        match Nat.ble 1 n with
        | false => true
        | true =>
          cbvNB x fun x =>
          cbvNB (Nat.mul y y) fun y2 =>
            Nat.ble (Nat.mul (Nat.mul (Nat.mul x x) x) u) (Nat.mul y2 y2)

private def curveLeafF (m : Sheet) (hiV rectM slope10 relM : Nat)
    (tj wr wG wH wg wh wC plo phi k v y : Nat) : Bool :=
  cbvNB (minN phi (spanCapF wG wH wg wC k)) fun d =>
  match Nat.ble plo d with
  | false => true
  | true =>
    let f := m.law.tax
    match Nat.ble k 11 with
    | true =>
      cbvNB (lowDegF d) fun ld =>
      cbvNB (overF (Nat.mul f.low (recipF (Nat.mul f.L₀ ld))) ld) fun u =>
      cbvNB (projectF f.base f.L f.C m.law.goal rectM slope10 relM wr ld wC) fun q =>
      let cap := match Nat.beq k 9 with | true => wC | false => match Nat.beq k 10 with | true => minN wC wh | false => wH
      let top := match Nat.beq k 9 with | true => 417619641 | false => 25100000000
      directEarnedF m.rate hiV f.s tj wG wH wg wh k plo u cap top q
    | false =>
      cbvNB (Nat.sub wH (Nat.div plo 2)) fun h =>
      cbvNB (recipF (Nat.mul f.L₂ d)) fun n =>
      let legOK : Bool :=
        curveRootsF k 100000000 (timesUpF 119700000 d) v y n (overUpF (timesUpF (timesUpF d d) h) n)
      match legOK with
      | false => false
      | true =>
        cbvNB (match Nat.beq k 12 with
          | true => overF (Nat.mul f.high n) (areaCostF d)
          | false =>
            match Nat.beq k 13 with
            | true => overF 100000000 (Nat.add (Nat.add (timesUpF f.g₁ (timesUpF d d)) (timesUpF f.g₂ (timesUpF h h))) (timesUpF f.g₃ (timesUpF d h)))
            | false => 0) fun u =>
        cbvNB (match Nat.beq k 14 with
          | true =>
            match Nat.ble 1 n with
            | true => minN 25100000000 (Nat.add (timesUpF f.d₁ (timesUpF d h)) (timesUpF f.d₂ y))
            | false => 25100000000
          | false => 25100000000) fun top =>
        cbvNB (projectF f.base f.L f.C m.law.goal rectM slope10 relM wr
          (match Nat.beq k 12 with | true => jetDegF d | false => invF d wr v) wH) fun q =>
        directEarnedF m.rate hiV f.s tj wG wH wg wh k plo u wH top q

private theorem curveRoots_eq (k u1 u2 t v y n x : Nat) (hu : u1 = u2) :
    curveRootsF k u1 t v y n x =
    decide ((13 ≤ k → (u2 + t) * u2 ≤ v ^ 2) ∧
      (k = 14 → 0 < n → x ^ 3 * u2 ≤ y ^ 4)) := by
  subst hu
  unfold curveRootsF
  cases h13 : Nat.ble 13 k with
  | false =>
    have hlt13 : ¬(13 ≤ k) := by intro h1; rw [Nat.ble_eq.mpr h1] at h13; exact Bool.noConfusion h13
    exact (decide_eq_true ⟨fun h1 => absurd h1 hlt13, fun h14 => by omega⟩).symm
  | true =>
    have hge13 : 13 ≤ k := Nat.ble_eq.mp h13
    dsimp only
    have hvEq : Nat.mul (Nat.add u1 t) u1 = (u1 + t) * u1 := rfl
    have hv2 : Nat.mul v v = v ^ 2 := (pr_pow2 v).symm
    rw [hvEq, hv2, ble_eq_decide]
    cases hv : decide ((u1 + t) * u1 ≤ v ^ 2) with
    | false =>
      have hne : ¬((u1 + t) * u1 ≤ v ^ 2) := of_decide_eq_false hv
      exact (decide_eq_false (fun hc => hne (hc.1 hge13))).symm
    | true =>
      have hvOK : (u1 + t) * u1 ≤ v ^ 2 := of_decide_eq_true hv
      dsimp only
      cases h14 : Nat.beq k 14 with
      | false =>
        have hn14 : k ≠ 14 := by intro h1; subst h1; exact Bool.noConfusion h14
        exact (decide_eq_true ⟨fun _ => hvOK, fun h1 => absurd h1 hn14⟩).symm
      | true =>
        have hk14 : k = 14 := Nat.eq_of_beq_eq_true h14
        dsimp only
        cases hn0 : Nat.ble 1 n with
        | false =>
          have hne : ¬(0 < n) := by
            intro h1
            have h1' : 1 ≤ n := h1
            rw [Nat.ble_eq.mpr h1'] at hn0; exact Bool.noConfusion hn0
          exact (decide_eq_true ⟨fun _ => hvOK, fun _ hp => absurd hp hne⟩).symm
        | true =>
          have hnPos : 0 < n := Nat.ble_eq.mp hn0
          dsimp only; rw [cbvNB_eq, cbvNB_eq]
          have hx3 : Nat.mul (Nat.mul (Nat.mul x x) x) u1 = x ^ 3 * u1 := by
            rw [pr_pow3 x]; rfl
          have hy4 : Nat.mul (Nat.mul y y) (Nat.mul y y) = y ^ 4 := (pr_pow4 y).symm
          rw [hx3, hy4, ble_eq_decide]
          cases hxy : decide (x ^ 3 * u1 ≤ y ^ 4) with
          | false =>
            have hne : ¬(x ^ 3 * u1 ≤ y ^ 4) := of_decide_eq_false hxy
            exact (decide_eq_false (fun hc => hne (hc.2 hk14 hnPos))).symm
          | true =>
            have hok : x ^ 3 * u1 ≤ y ^ 4 := of_decide_eq_true hxy
            exact (decide_eq_true ⟨fun _ => hvOK, fun _ _ => hok⟩).symm

private theorem curveLeafF_gt11_eq (m : Sheet) (w : Span) (lo d k v y h n : Nat) (hgt11 : ¬(k ≤ 11)) :
    (match curveRootsF k 100000000 (timesUpF 119700000 d) v y n (overUpF (timesUpF (timesUpF d d) h) n) with
     | false => false
     | true =>
       cbvNB (match Nat.beq k 12 with
         | true => overF (Nat.mul m.law.tax.high n) (areaCostF d)
         | false =>
           match Nat.beq k 13 with
           | true => overF 100000000 (Nat.add (Nat.add (timesUpF m.law.tax.g₁ (timesUpF d d)) (timesUpF m.law.tax.g₂ (timesUpF h h))) (timesUpF m.law.tax.g₃ (timesUpF d h)))
           | false => 0) fun u =>
       cbvNB (match Nat.beq k 14 with
         | true =>
           match Nat.ble 1 n with
           | true => minN 25100000000 (Nat.add (timesUpF m.law.tax.d₁ (timesUpF d h)) (timesUpF m.law.tax.d₂ y))
           | false => 25100000000
         | false => 25100000000) fun top =>
       cbvNB (projectF m.law.tax.base m.law.tax.L m.law.tax.C m.law.goal (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel) w.r
         (match Nat.beq k 12 with | true => jetDegF d | false => invF d w.r v) w.H) fun q =>
       directEarnedF m.rate (m.law.hi * 500000) m.law.tax.s w.time w.G w.H w.g w.h k lo u w.H top q) =
    (decide ((13 ≤ k → (unit + timesUp 119700000 d) * unit ≤ v ^ 2) ∧
      (k = 14 → 0 < n → overUp (timesUp (timesUp d d) h) n ^ 3 * unit ≤ y ^ 4)) &&
      m.earned (m.law.direct w k lo
        (if k = 12 then «over» (m.law.tax.high * n) (areaCostN d) else if k = 13 then
          «over» unit (timesUp m.law.tax.g₁ (timesUp d d) + timesUp m.law.tax.g₂ (timesUp h h) + timesUp m.law.tax.g₃ (timesUp d h))
          else 0)
        w.H
        (if k = 14 ∧ 0 < n then min (251 * unit) (timesUp m.law.tax.d₁ (timesUp d h) + timesUp m.law.tax.d₂ y) else 251 * unit)
        (m.law.project w.r (if k = 12 then jetDegreeN d else Tariff.inv d w.r v) w.H))) := by
  have hrt :
      curveRootsF k 100000000 (timesUpF 119700000 d) v y n (overUpF (timesUpF (timesUp d d) h) n) =
      decide ((13 ≤ k → (unit + timesUp 119700000 d) * unit ≤ v ^ 2) ∧
        (k = 14 → 0 < n → overUp (timesUp (timesUp d d) h) n ^ 3 * unit ≤ y ^ 4)) := by
    simp only [timesUpF_eq, overUpF_eq]
    exact curveRoots_eq k 100000000 unit (timesUp 119700000 d) v y n (overUp (timesUp (timesUp d d) h) n) rfl
  refine match_and_eq hrt ?_
  rw [← directEarnedF_eq]
  have hu :
      (match Nat.beq k 12 with
       | true => overF (Nat.mul m.law.tax.high n) (areaCostF d)
       | false =>
         match Nat.beq k 13 with
         | true => overF 100000000 (Nat.add (Nat.add (timesUpF m.law.tax.g₁ (timesUpF d d)) (timesUpF m.law.tax.g₂ (timesUpF h h))) (timesUpF m.law.tax.g₃ (timesUpF d h)))
         | false => 0) =
      (if k = 12 then «over» (m.law.tax.high * n) (areaCostN d) else if k = 13 then
        «over» unit (timesUp m.law.tax.g₁ (timesUp d d) + timesUp m.law.tax.g₂ (timesUp h h) + timesUp m.law.tax.g₃ (timesUp d h))
        else 0) := by
    cases h12 : Nat.beq k 12 with
    | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h12, ↓reduceIte, overF_eq, areaCostF_eq, pr_mul]
    | false =>
      have hn12 : k ≠ 12 := by intro h1; subst h1; exact Bool.noConfusion h12
      dsimp only; simp only [hn12, ↓reduceIte]
      cases h13 : Nat.beq k 13 with
      | true =>
        have hk13 : k = 13 := Nat.eq_of_beq_eq_true h13
        dsimp only; simp only [hk13, ↓reduceIte, overF_eq, timesUpF_eq, pr_add]; exact congrArg (fun u => «over» u _) rfl
      | false =>
        have hn13 : k ≠ 13 := by intro h1; subst h1; exact Bool.noConfusion h13
        dsimp only; simp only [hn13, ↓reduceIte]
  have htopGen : ∀ (e : Nat),
      (match Nat.beq k 14 with
       | true => match Nat.ble 1 n with | true => minN 25100000000 e | false => 25100000000
       | false => 25100000000) =
      (if k = 14 ∧ 0 < n then min (251 * unit) e else 251 * unit) := by
    intro e
    cases h14 : Nat.beq k 14 with
    | false =>
      have hn14 : k ≠ 14 := by intro h1; subst h1; exact Bool.noConfusion h14
      dsimp only; simp only [hn14, false_and, ↓reduceIte, pr_c251]
    | true =>
      have hk14 : k = 14 := Nat.eq_of_beq_eq_true h14
      dsimp only
      cases hn0 : Nat.ble 1 n with
      | false =>
        have hne : ¬(0 < n) := by
          intro h1; have h1' : 1 ≤ n := h1
          rw [Nat.ble_eq.mpr h1'] at hn0; exact Bool.noConfusion hn0
        dsimp only; simp only [hk14, hne, and_false, ↓reduceIte, pr_c251]
      | true =>
        have hnPos : 0 < n := Nat.ble_eq.mp hn0
        dsimp only; simp only [hk14, hnPos, and_self, ↓reduceIte, minN_eq, pr_c251]
  have htop :
      (match Nat.beq k 14 with
       | true =>
         match Nat.ble 1 n with
         | true => minN 25100000000 (Nat.add (timesUpF m.law.tax.d₁ (timesUpF d h)) (timesUpF m.law.tax.d₂ y))
         | false => 25100000000
       | false => 25100000000) =
      (if k = 14 ∧ 0 < n then min (251 * unit) (timesUp m.law.tax.d₁ (timesUp d h) + timesUp m.law.tax.d₂ y) else 251 * unit) := by
    rw [htopGen, timesUpF_eq, timesUpF_eq, timesUpF_eq, pr_add]
  have harg :
      (match Nat.beq k 12 with | true => jetDegF d | false => invF d w.r v) =
      (if k = 12 then jetDegreeN d else Tariff.inv d w.r v) := by
    cases h12 : Nat.beq k 12 with
    | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h12, ↓reduceIte, jetDegF_eq]
    | false =>
      have hn12 : k ≠ 12 := by intro h1; subst h1; exact Bool.noConfusion h12
      dsimp only; simp only [hn12, ↓reduceIte, invF_eq]
  have hq :
      projectF m.law.tax.base m.law.tax.L m.law.tax.C m.law.goal (m.law.rect * 1000000)
        (10 * m.law.slope) (1000000 * m.law.rel) w.r
        (match Nat.beq k 12 with | true => jetDegF d | false => invF d w.r v) w.H =
      m.law.project w.r (if k = 12 then jetDegreeN d else Tariff.inv d w.r v) w.H := by
    rw [projectF_eq, harg]
  exact cbvNB3_congr
    (fun u top q => directEarnedF m.rate (m.law.hi * 500000) m.law.tax.s w.time
      w.G w.H w.g w.h k lo u w.H top q)
    hu htop hq

private theorem curveLeafF_eq (m : Sheet) (p : Part) (k v y : Nat) (hk : 9 ≤ k) :
    let w := m.window p
    curveLeafF m (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
      w.time w.r w.G w.H w.g w.h w.C p.lo p.hi k v y =
    m.leaf p k v y := by
  dsimp only
  unfold curveLeafF Sheet.leaf Sheet.vacant Sheet.legal Sheet.ticket Sheet.top
  have hk1 : ¬(k ≤ 3) := by omega
  have hk2 : ¬(k < 9) := by omega
  simp only [hk1, hk2, ↓reduceIte]
  rw [cbvNB_eq, minN_eq, spanCapF_eq]
  generalize min p.hi ((m.window p).cap k) = d
  cases hvac : Nat.ble p.lo d with
  | false =>
    have hlt : d < p.lo := by
      have hne : ¬(p.lo ≤ d) := by intro h; rw [Nat.ble_eq.mpr h] at hvac; exact Bool.noConfusion hvac
      omega
    dsimp only; simp only [hlt, decide_true, Bool.true_or]
  | true =>
    have hge : ¬(d < p.lo) := by have := Nat.ble_eq.mp hvac; omega
    dsimp only; simp only [hge, decide_false, Bool.false_or]
    cases hk11 : Nat.ble k 11 with
    | true =>
      have h11 : k ≤ 11 := Nat.ble_eq.mp hk11
      have hleg : m.law.roots (m.window p) k p.lo d v y = true := by
        unfold Tariff.roots
        exact decide_eq_true ⟨fun h13 => by omega, fun h14 => by omega⟩
      rw [hleg, Bool.true_and]
      dsimp only
      unfold Tariff.curvePrice
      simp only [h11, ↓reduceIte]
      rw [← directEarnedF_eq]
      rw [cbvNB_eq, lowDegF_eq]
      rw [cbvNB_eq, overF_eq, recipF_eq, pr_mul, pr_mul]
      rw [cbvNB_eq, projectF_eq]
      have hcap :
          (match Nat.beq k 9 with | true => (m.window p).C | false => match Nat.beq k 10 with | true => minN (m.window p).C (m.window p).h | false => (m.window p).H) =
          (if k = 9 then (m.window p).C else if k = 10 then min (m.window p).C (m.window p).h else (m.window p).H) := by
        cases h9 : Nat.beq k 9 with
        | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h9, ↓reduceIte]
        | false =>
          have hn9 : k ≠ 9 := by intro h; subst h; exact Bool.noConfusion h9
          dsimp only; simp only [hn9, ↓reduceIte]
          cases h10 : Nat.beq k 10 with
          | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h10, ↓reduceIte, minN_eq]
          | false =>
            have hn10 : k ≠ 10 := by intro h; subst h; exact Bool.noConfusion h10
            dsimp only; simp only [hn10, ↓reduceIte]
      have htop :
          (match Nat.beq k 9 with | true => 417619641 | false => 25100000000) =
          (if k = 9 then 417619641 else 251 * unit) := by
        cases h9 : Nat.beq k 9 with
        | true => dsimp only; simp only [Nat.eq_of_beq_eq_true h9, ↓reduceIte]
        | false =>
          have hn9 : k ≠ 9 := by intro h; subst h; exact Bool.noConfusion h9
          dsimp only; simp only [hn9, ↓reduceIte, pr_c251]
      rw [hcap, htop]
    | false =>
      have hgt11 : ¬(k ≤ 11) := by intro h; rw [Nat.ble_eq.mpr h] at hk11; exact Bool.noConfusion hk11
      dsimp only
      rw [cbvNB_eq, pr_sub, pr_div, cbvNB_eq, recipF_eq]
      have hmul : Nat.mul m.law.tax.L₂ d = m.law.tax.L₂ * d := rfl
      rw [hmul]
      unfold Tariff.roots Tariff.curvePrice
      simp only [hgt11, ↓reduceIte]
      exact curveLeafF_gt11_eq m (m.window p) p.lo d k v y ((m.window p).H - p.lo / 2) (reciprocalN (m.law.tax.L₂ * d)) hgt11

private def prCheckFast (m : Sheet) (s : Script) (hiV rectM slope10 relM A0 U0 lossCond k : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | n + 1, pi, pj, plo, phi, ptag, ti, tj, wr, wG, wH, wg, wh, wC, i =>
    cbvNB (s.op i) fun c =>
    cbvNB (Nat.mod c 4) fun t =>
    cbvNB (Nat.div c 4) fun v =>
    match Nat.beq t 0 with
    | true =>
      match Nat.ble k 3 with
      | true => fixedEarnedF m hiV rectM slope10 relM tj wr wG wH wC k
      | false =>
        match Nat.ble k 8 with
        | true => axisLeafF m hiV rectM slope10 relM A0 U0 lossCond tj wr wG wH wg wh wC ptag v
        | false =>
          cbvNB (s.root i) fun ry =>
            curveLeafF m hiV rectM slope10 relM tj wr wG wH wg wh wC plo phi k v ry
    | false =>
      match Nat.beq t 1 with
      | true =>
        cbvNB (Nat.div (Nat.add pi pj) 2) fun mid =>
        cbvNB (m.tick mid) fun tmid =>
        let rmid := m.row mid
        match prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
            pi mid plo phi ptag ti tmid wr rmid.G rmid.H rmid.g rmid.h rmid.C (Nat.add i 1) with
        | false => false
        | true =>
          cbvNB (spanRF tmid) fun wrmid =>
            prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
              mid pj plo phi ptag tmid tj wrmid wG wH wg wh wC (Nat.add i v)
      | false =>
        match Nat.ble k 8 with
        | true =>
          match Nat.ble 4 k with
          | false => false
          | true =>
            let b := m.book ptag
            cbvNB b.l fun bl =>
            match Nat.beq bl 0 with
            | true => false
            | false =>
              match prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
                  pi pj plo phi bl ti tj wr wG wH wg wh wC (Nat.add i 1) with
              | false => false
              | true =>
                cbvNB b.r fun br =>
                  prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
                    pi pj plo phi br ti tj wr wG wH wg wh wC (Nat.add i v)
        | false =>
          cbvNB (minN phi (spanCapF wG wH wg wC k)) fun h =>
          cbvNB (Nat.div (Nat.add plo h) 2) fun mid =>
          match prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
              pi pj plo mid ptag ti tj wr wG wH wg wh wC (Nat.add i 1) with
          | false => false
          | true =>
            prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond k n
              pi pj mid h ptag ti tj wr wG wH wg wh wC (Nat.add i v)

private theorem prCheckFast_eq (m : Sheet) (s : Script) :
    ∀ n (p : Part) i,
      let w := m.window p
      let lossCond := if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0
      prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
        (m.law.tax.A 0) (m.law.tax.U 0) lossCond s.kind n
        p.i p.j p.lo p.hi p.tag w.start w.time w.r w.G w.H w.g w.h w.C i =
      s.check m n p i
  | 0, _, _ => by unfold prCheckFast Script.check; rfl
  | n + 1, p, i => by
    dsimp only
    unfold prCheckFast Script.check
    rw [cbvNB_eq, cbvNB_eq, cbvNB_eq, pr_mod, pr_div]
    generalize s.op i = c
    cases ht0 : Nat.beq (c % 4) 0 with
    | true =>
      have h0 : c % 4 = 0 := Nat.eq_of_beq_eq_true ht0
      dsimp only; simp only [h0, ↓reduceIte]
      cases hk3 : Nat.ble s.kind 3 with
      | true =>
        have h3 : s.kind ≤ 3 := Nat.ble_eq.mp hk3
        dsimp only
        unfold Sheet.leaf Sheet.vacant Sheet.legal Sheet.ticket
        simp only [h3, ↓reduceIte, Bool.false_or, Bool.true_and]
        exact fixedEarnedF_eq m (m.window p) s.kind
      | false =>
        have hn3 : ¬(s.kind ≤ 3) := by intro h; rw [Nat.ble_eq.mpr h] at hk3; exact Bool.noConfusion hk3
        dsimp only
        cases hk8 : Nat.ble s.kind 8 with
        | true =>
          have h8 : s.kind < 9 := by have := Nat.ble_eq.mp hk8; omega
          dsimp only
          exact axisLeafF_eq m p s.kind (c / 4) (s.root i) hn3 h8
        | false =>
          have h9 : 9 ≤ s.kind := by
            have hne : ¬(s.kind ≤ 8) := by intro h; rw [Nat.ble_eq.mpr h] at hk8; exact Bool.noConfusion hk8
            omega
          dsimp only; rw [cbvNB_eq]
          exact curveLeafF_eq m p s.kind (c / 4) (s.root i) h9
    | false =>
      have hn0 : c % 4 ≠ 0 := by intro h; rw [h] at ht0; exact Bool.noConfusion ht0
      dsimp only; simp only [hn0, ↓reduceIte]
      cases ht1 : Nat.beq (c % 4) 1 with
      | true =>
        have h1 : c % 4 = 1 := Nat.eq_of_beq_eq_true ht1
        dsimp only; simp only [h1, true_or, decide_true, Bool.true_and]
        rw [cbvNB_eq, pr_div, pr_add, cbvNB_eq, pr_add]
        have hL :
            prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
              (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
              s.kind n p.i ((p.i + p.j) / 2) p.lo p.hi p.tag (m.window p).start (m.tick ((p.i + p.j) / 2))
              (m.window p).r (m.row ((p.i + p.j) / 2)).G (m.row ((p.i + p.j) / 2)).H
              (m.row ((p.i + p.j) / 2)).g (m.row ((p.i + p.j) / 2)).h (m.row ((p.i + p.j) / 2)).C (i + 1) =
            s.check m n (m.child p s.kind 1 false) (i + 1) := by
          have := prCheckFast_eq m s n (m.child p s.kind 1 false) (i + 1)
          have hr : (m.window (m.child p s.kind 1 false)).r = (m.window p).r := by
            simp only [Sheet.child, Sheet.window, Span.r, ↓reduceIte, Bool.false_eq_true]
            rfl
          dsimp only at this
          rw [hr] at this
          simpa only [Sheet.child, Sheet.window, ↓reduceIte, Bool.false_eq_true] using this
        have hR :
            prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
              (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
              s.kind n ((p.i + p.j) / 2) p.j p.lo p.hi p.tag (m.tick ((p.i + p.j) / 2)) (m.window p).time
              (spanRF (m.tick ((p.i + p.j) / 2))) (m.window p).G (m.window p).H
              (m.window p).g (m.window p).h (m.window p).C (i + c / 4) =
            s.check m n (m.child p s.kind 1 true) (i + c / 4) := by
          have := prCheckFast_eq m s n (m.child p s.kind 1 true) (i + c / 4)
          have hsr : spanRF (m.tick ((p.i + p.j) / 2)) = (m.window (m.child p s.kind 1 true)).r := by
            have hw := spanRF_eq (m.window (m.child p s.kind 1 true))
            simpa only [Sheet.child, Sheet.window, ↓reduceIte] using hw
          rw [hsr]
          simpa only [Sheet.child, Sheet.window, ↓reduceIte] using this
        rw [hL]
        cases s.check m n (m.child p s.kind 1 false) (i + 1) with
        | false => rfl
        | true => dsimp only; simp only [Bool.true_and]; rw [cbvNB_eq, pr_add]; exact hR
      | false =>
        have hn1 : c % 4 ≠ 1 := by intro h; rw [h] at ht1; exact Bool.noConfusion ht1
        dsimp only
        cases hk8 : Nat.ble s.kind 8 with
        | true =>
          have hlt9 : s.kind < 9 := by have := Nat.ble_eq.mp hk8; omega
          have hnot9 : ¬(9 ≤ s.kind) := by omega
          dsimp only
          cases hk4 : Nat.ble 4 s.kind with
          | false =>
            have hle3 : ¬(3 < s.kind) := by
              have hne : ¬(4 ≤ s.kind) := by intro h; rw [Nat.ble_eq.mpr h] at hk4; exact Bool.noConfusion hk4
              omega
            dsimp only; simp [hn1, hnot9, hle3]
          | true =>
            have hgt3 : 3 < s.kind := by have := Nat.ble_eq.mp hk4; omega
            dsimp only; rw [cbvNB_eq]
            cases hbl : Nat.beq (m.book p.tag).l 0 with
            | true =>
              have h0 : (m.book p.tag).l = 0 := Nat.eq_of_beq_eq_true hbl
              dsimp only; simp [hn1, hnot9, h0]
            | false =>
              have hne : (m.book p.tag).l ≠ 0 := by intro h; rw [h] at hbl; exact Bool.noConfusion hbl
              dsimp only
              have hcond : decide (c % 4 = 1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) = true :=
                decide_eq_true (Or.inr (Or.inr ⟨hgt3, hne⟩))
              rw [hcond, Bool.true_and, pr_add]
              have hL :
                  prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
                    (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
                    s.kind n p.i p.j p.lo p.hi (m.book p.tag).l (m.window p).start (m.window p).time
                    (m.window p).r (m.window p).G (m.window p).H (m.window p).g (m.window p).h (m.window p).C (i + 1) =
                  s.check m n (m.child p s.kind (c % 4) false) (i + 1) := by
                have := prCheckFast_eq m s n (m.child p s.kind (c % 4) false) (i + 1)
                simpa only [Sheet.child, Sheet.window, hn1, hlt9, ↓reduceIte, Bool.false_eq_true] using this
              have hR :
                  prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
                    (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
                    s.kind n p.i p.j p.lo p.hi (m.book p.tag).r (m.window p).start (m.window p).time
                    (m.window p).r (m.window p).G (m.window p).H (m.window p).g (m.window p).h (m.window p).C (i + c / 4) =
                  s.check m n (m.child p s.kind (c % 4) true) (i + c / 4) := by
                have := prCheckFast_eq m s n (m.child p s.kind (c % 4) true) (i + c / 4)
                simpa only [Sheet.child, Sheet.window, hn1, hlt9, ↓reduceIte] using this
              rw [hL]
              cases s.check m n (m.child p s.kind (c % 4) false) (i + 1) with
              | false => rfl
              | true => dsimp only; simp only [Bool.true_and]; rw [cbvNB_eq, pr_add]; exact hR
        | false =>
          have h9 : 9 ≤ s.kind := by
            have hne : ¬(s.kind ≤ 8) := by intro h; rw [Nat.ble_eq.mpr h] at hk8; exact Bool.noConfusion hk8
            omega
          have hnotlt9 : ¬(s.kind < 9) := by omega
          dsimp only
          have hcond : decide (c % 4 = 1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.book p.tag).l ≠ 0) = true :=
            decide_eq_true (Or.inr (Or.inl h9))
          rw [hcond, Bool.true_and]
          rw [cbvNB_eq, minN_eq, spanCapF_eq]
          rw [cbvNB_eq, pr_div, pr_add, pr_add]
          have hL :
              prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
                (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
                s.kind n p.i p.j p.lo ((p.lo + min p.hi ((m.window p).cap s.kind)) / 2) p.tag
                (m.window p).start (m.window p).time (m.window p).r (m.window p).G (m.window p).H
                (m.window p).g (m.window p).h (m.window p).C (i + 1) =
              s.check m n (m.child p s.kind (c % 4) false) (i + 1) := by
            have := prCheckFast_eq m s n (m.child p s.kind (c % 4) false) (i + 1)
            simpa only [Sheet.child, Sheet.top, Sheet.window, hn1, hnotlt9, ↓reduceIte, Bool.false_eq_true] using this
          have hR :
              prCheckFast m s (m.law.hi * 500000) (m.law.rect * 1000000) (10 * m.law.slope) (1000000 * m.law.rel)
                (m.law.tax.A 0) (m.law.tax.U 0) (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0)
                s.kind n p.i p.j ((p.lo + min p.hi ((m.window p).cap s.kind)) / 2) (min p.hi ((m.window p).cap s.kind)) p.tag
                (m.window p).start (m.window p).time (m.window p).r (m.window p).G (m.window p).H
                (m.window p).g (m.window p).h (m.window p).C (i + c / 4) =
              s.check m n (m.child p s.kind (c % 4) true) (i + c / 4) := by
            have := prCheckFast_eq m s n (m.child p s.kind (c % 4) true) (i + c / 4)
            simpa only [Sheet.child, Sheet.top, Sheet.window, hn1, hnotlt9, ↓reduceIte] using this
          rw [hL]
          cases s.check m n (m.child p s.kind (c % 4) false) (i + 1) with
          | false => rfl
          | true => dsimp only; simp only [Bool.true_and, pr_add]; exact hR

def Script.fits (s : Script) (m : Sheet) : Bool :=
  cbvNB (Nat.mul m.law.hi 500000) fun hiV =>
  cbvNB (Nat.mul m.law.rect 1000000) fun rectM =>
  cbvNB (Nat.mul 10 m.law.slope) fun slope10 =>
  cbvNB (Nat.mul 1000000 m.law.rel) fun relM =>
  cbvNB (m.law.tax.A 0) fun A0 =>
  cbvNB (m.law.tax.U 0) fun U0 =>
  let lossCond := match Nat.ble m.law.tax.L 68998 with
    | true => match Nat.ble m.law.tax.C 1960000000 with | true => 1 | false => 0
    | false => 0
  cbvNB (m.tick 0) fun t0 =>
  cbvNB (m.tick m.n) fun tn =>
  cbvNB (spanRF t0) fun wr0 =>
  let rn := m.row m.n
  cbvNB (Nat.mul 2 rn.C) fun hi0 =>
    prCheckFast m s hiV rectM slope10 relM A0 U0 lossCond s.kind 30
      0 m.n 15000000 hi0 s.first t0 tn wr0 rn.G rn.H rn.g rn.h rn.C 0

theorem Script.fits_eq (s : Script) (m : Sheet) :
    s.fits m = s.check m 30 (m.beginAt s) 0 := by
  unfold Script.fits
  rw [cbvNB_eq, cbvNB_eq, cbvNB_eq, cbvNB_eq, cbvNB_eq, cbvNB_eq]
  rw [cbvNB_eq, cbvNB_eq, cbvNB_eq, cbvNB_eq]
  simp only [pr_mul]
  have hlc :
      (match Nat.ble m.law.tax.L 68998 with
       | true => match Nat.ble m.law.tax.C 1960000000 with | true => 1 | false => 0
       | false => 0) =
      (if m.law.tax.L ≤ 68998 ∧ m.law.tax.C ≤ 1960000000 then 1 else 0) := by
    cases h1 : Nat.ble m.law.tax.L 68998 with
    | false =>
      have hne : ¬(m.law.tax.L ≤ 68998) := by intro h; rw [Nat.ble_eq.mpr h] at h1; exact Bool.noConfusion h1
      dsimp only; simp only [hne, false_and, ↓reduceIte]
    | true =>
      have hle1 : m.law.tax.L ≤ 68998 := Nat.ble_eq.mp h1
      cases h2 : Nat.ble m.law.tax.C 1960000000 with
      | false =>
        have hne : ¬(m.law.tax.C ≤ 1960000000) := by intro h; rw [Nat.ble_eq.mpr h] at h2; exact Bool.noConfusion h2
        dsimp only; simp only [hle1, hne, and_false, ↓reduceIte]
      | true =>
        have hle2 : m.law.tax.C ≤ 1960000000 := Nat.ble_eq.mp h2
        dsimp only; simp only [hle1, hle2, and_self, ↓reduceIte]
  rw [hlc]
  have hsr : spanRF (m.tick 0) = (m.window (m.beginAt s)).r := by
    have hw := spanRF_eq (m.window (m.beginAt s))
    simpa only [Sheet.window, Sheet.beginAt] using hw
  rw [hsr]
  have := prCheckFast_eq m s 30 (m.beginAt s) 0
  simpa only [Sheet.window, Sheet.beginAt] using this
end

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
  exact Script.sound hp hq (by rw [← Script.fits_eq]; exact h.rows.mem hs)
end Iris71.Certificate.Corridor.Auction
