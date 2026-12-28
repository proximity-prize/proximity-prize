-- Optimized kernel evaluator (pure-Nat short-circuiting Price.earnedFast / Tariff.*Fast / Script.check) over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); all mathematical statements preserved.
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

def natMax (a b : ℕ) : ℕ := bif a.ble b then b else a
def natMin (a b : ℕ) : ℕ := bif a.ble b then a else b

private theorem bif_eq_ite {α : Type*} (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) (x y : α) :
    (bif b then x else y) = if p then x else y := by
  cases b
  · have hnp : ¬ p := fun hp => Bool.false_ne_true (h.mpr hp)
    simp [if_neg hnp]
  · simp [if_pos (h.mp rfl)]

private theorem not_beq_iff (a b : ℕ) : (!a.beq b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private theorem not_ble_iff (x thr : ℕ) : (!(x.ble thr)) = true ↔ thr < x := by
  cases h : x.ble thr
  · have hlt : thr < x :=
      Nat.lt_of_not_ge fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
    simp [hlt]
  · have hle : x ≤ thr := Nat.ble_eq.mp h
    simp [Nat.not_lt.mpr hle]

theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : a.ble b
  · have hlt : b < a :=
      Nat.lt_of_not_ge fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
    simp [max_eq_left hlt.le]
  · simp [max_eq_right (Nat.ble_eq.mp h)]

theorem natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : a.ble b
  · have hlt : b < a :=
      Nat.lt_of_not_ge fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
    simp [min_eq_right hlt.le]
  · simp [min_eq_left (Nat.ble_eq.mp h)]

def Price.sizeFast (p : Price) (hi : ℕ) : ℕ :=
  natMax (natMax (10000000000000000 / p.fee) (p.q * 100000000 / (hi * 500000)))
         (natMax (p.g * 100000000 / p.first) (p.h * 100000000 / p.second))

theorem Price.sizeFast_eq (p : Price) (hi : ℕ) : p.sizeFast hi = p.size hi := by
  simp only [Price.sizeFast, Price.size, portion, natMax_eq,
    show (100000000 * 100000000 : ℕ) = 10000000000000000 from rfl]

private theorem cond_size_eq (p : Price) (hi : ℕ) (hasSz : Bool) (sz : ℕ)
    (hsz : hasSz = true → sz = p.size hi) :
    (bif hasSz then sz else p.sizeFast hi) = p.size hi := by
  cases hasSz
  · rw [Bool.cond_false]; exact p.sizeFast_eq hi
  · rw [Bool.cond_true]; exact hsz rfl

def Price.rateAt (p : Price) : ℕ → ℕ
  | 0 => p.g
  | 1 => p.h
  | 2 => p.direct
  | _ => p.other

def Price.oneAt (p : Price) : ℕ → ℕ
  | 0 => p.jet
  | 1 => p.front
  | _ => 0

def Price.lotsCheck (p : Price) (hi thr : ℕ) (hasSz : Bool) (sz : ℕ) (acc : ℕ) : List Lot → Bool
  | [] => !(acc.ble thr)
  | a :: rest =>
    bif !(acc.ble thr) then true
    else bif a.steps.beq 0 then
      p.lotsCheck hi thr hasSz sz (acc + (a.weight * (a.stop - p.time) / 100000000) * p.rateAt a.slot) rest
    else
      let one := p.oneAt a.slot
      bif one.beq 0 then
        p.lotsCheck hi thr hasSz sz acc rest
      else
        let st := natMin a.steps ((one * ((a.steps + 1) * (a.stop - p.time)) - 1) / a.denom)
        bif st.beq 0 then
          p.lotsCheck hi thr hasSz sz acc rest
        else
          let sz' := bif hasSz then sz else p.sizeFast hi
          p.lotsCheck hi thr true sz' (acc + sz' * a.weight * st / a.steps) rest

def Price.earnedFast (p : Price) (hi : ℕ) (s : Scheme) : Bool :=
  let acc0 := s.main * p.q
  bif !(acc0.ble 9999999999999999) then true
  else p.lotsCheck hi 9999999999999999 false 0 acc0 s.lots

theorem Price.lotsCheck_iff (p : Price) (hi thr : ℕ) (lots : List Lot) (hasSz : Bool) (sz acc : ℕ)
    (hsz : hasSz = true → sz = p.size hi) :
    p.lotsCheck hi thr hasSz sz acc lots = true ↔
      thr < acc + (lots.map (p.quote hi).earned).sum := by
  induction lots generalizing hasSz sz acc with
  | nil =>
    simp only [Price.lotsCheck, List.map_nil, List.sum_nil, add_zero, not_ble_iff]
  | cons a rest ih =>
    rw [Price.lotsCheck]
    cases hacc : acc.ble thr
    · simp only [Bool.not_false, Bool.cond_true, true_iff]
      have hlt : thr < acc := (not_ble_iff acc thr).mp (by rw [hacc]; rfl)
      exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    · simp only [Bool.not_true, Bool.cond_false]
      have hrate : p.rateAt a.slot = (p.quote hi).rate a.slot := by
        rcases a.slot with _ | _ | _ | _ <;> rfl
      have hone : p.oneAt a.slot = (p.quote hi).one a.slot := by
        rcases a.slot with _ | _ | _ <;> rfl
      cases hst0 : a.steps.beq 0
      · simp only [Bool.cond_false]
        have hne : a.steps ≠ 0 := fun h => Bool.false_ne_true (hst0.symm.trans (Nat.beq_eq.mpr h))
        cases ho0 : (p.oneAt a.slot).beq 0
        · simp only [Bool.cond_false]
          cases hst : (natMin a.steps ((p.oneAt a.slot * ((a.steps + 1) * (a.stop - p.time)) - 1) / a.denom)).beq 0
          · simp only [Bool.cond_false]
            have hsz1 : (bif hasSz then sz else p.sizeFast hi) = p.size hi :=
              cond_size_eq p hi hasSz sz hsz
            set st := natMin a.steps ((p.oneAt a.slot * ((a.steps + 1) * (a.stop - p.time)) - 1) / a.denom)
            have he : (p.quote hi).earned a = p.size hi * a.weight * st / a.steps := by
              rw [Quote.earned, if_neg hne, Quote.steps, ← hone, ← natMin_eq]
              rfl
            rw [hsz1, ih true (p.size hi) _ (fun _ => rfl)]
            simp only [List.map_cons, List.sum_cons, he, Nat.add_assoc]
          · simp only [Bool.cond_true]
            rw [ih hasSz sz acc hsz]
            have hst_eq : (p.quote hi).steps a = 0 := by
              have h0 := Nat.beq_eq.mp hst
              rw [Quote.steps, ← hone, ← natMin_eq]; exact h0
            have he : (p.quote hi).earned a = 0 := by
              simp only [Quote.earned, if_neg hne, hst_eq, Nat.mul_zero, Nat.zero_div]
            simp only [List.map_cons, List.sum_cons, he, Nat.zero_add]
        · simp only [Bool.cond_true]
          rw [ih hasSz sz acc hsz]
          have ho_eq : (p.quote hi).one a.slot = 0 := by rw [← hone]; exact Nat.beq_eq.mp ho0
          have hst_eq : (p.quote hi).steps a = 0 := by
            simp only [Quote.steps, ho_eq, Nat.zero_mul, Nat.zero_sub, Nat.zero_div, Nat.min_zero]
          have he : (p.quote hi).earned a = 0 := by
            simp only [Quote.earned, if_neg hne, hst_eq, Nat.mul_zero, Nat.zero_div]
          simp only [List.map_cons, List.sum_cons, he, Nat.zero_add]
      · simp only [Bool.cond_true]
        have h0 : a.steps = 0 := Nat.beq_eq.mp hst0
        rw [ih hasSz sz _ hsz]
        have he : (p.quote hi).earned a = (a.weight * (a.stop - p.time) / 100000000) * p.rateAt a.slot := by
          simp only [Quote.earned, Price.quote, if_pos h0, hrate]
        simp only [List.map_cons, List.sum_cons, he, Nat.add_assoc]

theorem Price.earnedFast_iff (p : Price) (hi : ℕ) (s : Scheme) :
    p.earnedFast hi s = true ↔ 10000000000000000 ≤ (p.quote hi).score s := by
  unfold Price.earnedFast Quote.score
  dsimp only
  have hthr : ∀ n : ℕ, (9999999999999999 < n) ↔ (10000000000000000 ≤ n) := fun n => by omega
  cases h0 : (s.main * p.q).ble 9999999999999999
  · simp only [Bool.not_false, Bool.cond_true, true_iff]
    have hlt : 9999999999999999 < s.main * p.q := (not_ble_iff _ _).mp (by rw [h0]; rfl)
    exact (hthr _).mp (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
  · simp only [Bool.not_true, Bool.cond_false]
    rw [p.lotsCheck_iff hi 9999999999999999 s.lots false 0 (s.main * p.q) (fun h => absurd h Bool.false_ne_true)]
    exact hthr _

theorem Price.earnedFast_eq (p : Price) (hi : ℕ) (s : Scheme) :
    p.earnedFast hi s = decide (10000000000000000 ≤ (p.quote hi).score s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact p.earnedFast_iff hi s

def Span.rFast (w : Span) : ℕ :=
  bif w.start.ble 900000 then 0 else w.start - 215000

theorem Span.rFast_eq (w : Span) : w.rFast = w.r := by
  unfold Span.rFast Span.r
  cases h : w.start.ble 900000
  · have hlt : ¬ w.start ≤ 900000 := fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
    simp [if_neg hlt]
  · simp [if_pos (Nat.ble_eq.mp h)]

def Span.capFast (w : Span) (k : ℕ) : ℕ :=
  bif k.beq 9 then 2 * w.C
  else bif k.beq 10 then w.g
  else bif k.beq 11 then 2 * w.H
  else natMin w.G (2 * w.H)

theorem Span.capFast_eq (w : Span) (k : ℕ) : w.capFast k = w.cap k := by
  unfold Span.capFast Span.cap
  cases h9 : k.beq 9
  · have hne9 : k ≠ 9 := fun h => Bool.false_ne_true (h9.symm.trans (Nat.beq_eq.mpr h))
    simp only [Bool.cond_false, if_neg hne9]
    cases h10 : k.beq 10
    · have hne10 : k ≠ 10 := fun h => Bool.false_ne_true (h10.symm.trans (Nat.beq_eq.mpr h))
      simp only [Bool.cond_false, if_neg hne10]
      cases h11 : k.beq 11
      · have hne11 : k ≠ 11 := fun h => Bool.false_ne_true (h11.symm.trans (Nat.beq_eq.mpr h))
        simp only [Bool.cond_false, if_neg hne11, natMin_eq]
      · simp [Nat.beq_eq.mp h11]
    · simp [Nat.beq_eq.mp h10]
  · simp [Nat.beq_eq.mp h9]

def reciprocalNFast (z : ℕ) : ℕ :=
  let e := 100000000 - (z / 274860000 + 1)
  natMin (1000 * e * e / (4001 * (100000000 + e))) 11235955

theorem reciprocalNFast_eq (z : ℕ) : reciprocalNFast z = reciprocalN z := by
  simp only [reciprocalNFast, reciprocalN, unit, natMin_eq, min_comm]

def perDegreeFast (l u b top : ℕ) : ℕ :=
  natMax (l * 100000000 / top) ((l * u / 100000000) * 100000000 / (b - l / 2))

theorem perDegreeFast_eq (l u b top : ℕ) : perDegreeFast l u b top = perDegree l u b top := by
  simp only [perDegreeFast, perDegree, «over», times, unit, natMax_eq]

def lowDegreeNFast (g : ℕ) : ℕ :=
  natMax (610000000 * g / 100000000 + 1) 1000000000

theorem lowDegreeNFast_eq (g : ℕ) : lowDegreeNFast g = lowDegreeN g := by
  simp only [lowDegreeNFast, lowDegreeN, timesUp, times, unit, natMax_eq, max_comm,
    show (10 * 100000000 : ℕ) = 1000000000 from rfl]

def areaCostNFast (g : ℕ) : ℕ :=
  natMax (3720000000 * g / 100000000 + 1)
         ((1330000000 * (g * g / 100000000 + 1) / 100000000 + 1) + 200000000)

theorem areaCostNFast_eq (g : ℕ) : areaCostNFast g = areaCostN g := by
  unfold areaCostNFast areaCostN timesUp times unit
  rw [natMax_eq, show (2 * 100000000 : ℕ) = 200000000 from rfl]

namespace Tariff
def lineFast (p : Tariff) (r d : ℕ) : ℕ :=
  ((p.tax.base * r * reciprocalNFast (p.tax.L * d)) / 100000000) * 100000000 / d

theorem lineFast_eq (p : Tariff) (r d : ℕ) : p.lineFast r d = p.line r d := by
  simp only [lineFast, line, «over», times, unit, reciprocalNFast_eq]

def etaFast (p : Tariff) (r : ℕ) : ℕ :=
  let y := r + 170000
  y * y * p.goal / natMax (p.rect * 1000000) (10 * p.slope * y + 1000000 * p.rel)

theorem etaFast_eq (p : Tariff) (r : ℕ) : p.etaFast r = p.eta r := by
  simp only [etaFast, eta, natMax_eq]

def cartFast (p : Tariff) (r : ℕ) : ℕ :=
  let c := p.tax.C
  let t := bif !(r.ble 3999999) && c.ble 2000000000 then (100 * c + 100) / 101 else c
  p.lineFast r (t * 100000000 / r + 1)

theorem cartFast_eq (p : Tariff) (r : ℕ) : p.cartFast r = p.cart r := by
  unfold cartFast cart
  dsimp only
  rw [lineFast_eq]
  have hr4 : (!(r.ble 3999999)) = true ↔ 4000000 ≤ r := by
    cases h : r.ble 3999999
    · have hlt : 3999999 < r :=
        Nat.lt_of_not_ge fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
      simp; omega
    · have hle : r ≤ 3999999 := Nat.ble_eq.mp h
      simp; omega
  rw [bif_eq_ite _ (4000000 ≤ r ∧ p.tax.C ≤ 2000000000) (by simp [hr4, Nat.ble_eq])]
  rfl

def payFast (p : Tariff) (r n : ℕ) : ℕ :=
  bif r.beq 0 then 0 else natMin (p.etaFast r) (natMax (p.cartFast r) n)

theorem payFast_eq (p : Tariff) (r n : ℕ) : p.payFast r n = p.pay r n := by
  unfold payFast pay
  cases h : r.beq 0
  · have hne : r ≠ 0 := fun h0 => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr h0))
    simp [if_neg hne, natMin_eq, natMax_eq, etaFast_eq, cartFast_eq]
  · simp [Nat.beq_eq.mp h]

def projectFast (p : Tariff) (r d cap : ℕ) : ℕ :=
  bif r.beq 0 then 0 else
    p.payFast r (natMin (p.lineFast r (101000000 * d / 100000000 + 1)) (p.tax.base * r * 100000000 / (8 * cap)))

theorem projectFast_eq (p : Tariff) (r d cap : ℕ) : p.projectFast r d cap = p.project r d cap := by
  unfold projectFast project
  cases h : r.beq 0
  · simp [payFast_eq, natMin_eq, lineFast_eq, timesUp, times, «over», unit]
  · simp [Nat.beq_eq.mp h, pay]

def fixedFast (p : Tariff) (k : ℕ) (w : Span) : Price :=
  let q := p.payFast w.rFast 0
  bif k.beq 1 then
    let proper := 10000000000000000 / natMax (p.tax.proper * (w.C + 3500000000) / 100000000 + 1) 6000000
    ⟨w.time, q, 0, 0, proper, 0, 0, 0, 25100000000, 0, 0⟩
  else bif k.beq 2 then
    ⟨w.time, q, 0, 0, 0, 3300330033, 0, 0, 25100000000, 0, 0⟩
  else
    let x := natMax w.G w.H + 3800000000
    let u := 10000000000000000 / (p.tax.curve * (x * x / 100000000 + 1) / 100000000 + 1)
    ⟨w.time, q, 0, u, u, 0, 0, 0, 25100000000, 0, w.H⟩

theorem fixedFast_eq (p : Tariff) (k : ℕ) (w : Span) : p.fixedFast k w = p.fixed k w := by
  unfold fixedFast fixed
  dsimp only
  have h100 : (100000000 * 100000000 : ℕ) = 10000000000000000 := rfl
  have h251 : (251 * 100000000 : ℕ) = 25100000000 := rfl
  have h35 : (35 * 100000000 : ℕ) = 3500000000 := rfl
  have h38 : (38 * 100000000 : ℕ) = 3800000000 := rfl
  cases h1 : k.beq 1
  · have hne1 : k ≠ 1 := fun h => Bool.false_ne_true (h1.symm.trans (Nat.beq_eq.mpr h))
    simp only [Bool.cond_false, if_neg hne1]
    cases h2 : k.beq 2
    · have hne2 : k ≠ 2 := fun h => Bool.false_ne_true (h2.symm.trans (Nat.beq_eq.mpr h))
      simp only [Bool.cond_false, if_neg hne2, payFast_eq, Span.rFast_eq, natMax_eq,
        «over», timesUp, times, unit, h100, h251, h38]
    · simp only [Bool.cond_true, if_pos (Nat.beq_eq.mp h2), payFast_eq, Span.rFast_eq,
        «over», unit, h100, h251]
  · simp only [Bool.cond_true, if_pos (Nat.beq_eq.mp h1), payFast_eq, Span.rFast_eq, natMax_eq,
      max_comm, «over», timesUp, times, unit, h100, h251, h35]

def directOfAB (w : Span) (k l a b q : ℕ) : Price :=
  let k9 := k.beq 9
  let k10 := k.beq 10
  let jet := !k9 && !(k.beq 11)
  ⟨w.time, q,
   bif jet then a else 0,
   bif k9 then 0 else b,
   b, a / 2,
   bif jet && Nat.blt 0 a then l else 0,
   bif !k9 && Nat.blt 0 b then l / 2 else 0,
   25100000000,
   bif k10 then w.g else w.G,
   bif k10 then w.h else w.H⟩

def directFast (p : Tariff) (w : Span) (k l u cap top q : ℕ) : Price :=
  let a := perDegreeFast l u cap top
  directOfAB w k l a (natMax (a / 2 + u) (p.tax.s * q / 100000000)) q

theorem directFast_eq (p : Tariff) (w : Span) (k l u cap top q : ℕ) :
    p.directFast w k l u cap top q = p.direct w k l u cap top q := by
  unfold directFast direct directOfAB
  dsimp only
  rw [perDegreeFast_eq, natMax_eq]
  set a := perDegree l u cap top
  set b := max (a / 2 + u) (times p.tax.s q)
  have hb : max (a / 2 + u) (p.tax.s * q / 100000000) = b := rfl
  have h251 : (25100000000 : ℕ) = 251 * unit := rfl
  rw [hb, h251]
  simp only [
      bif_eq_ite (!k.beq 9 && !k.beq 11) (k ≠ 9 ∧ k ≠ 11) (by simp only [Bool.and_eq_true, not_beq_iff]),
      bif_eq_ite (k.beq 9) (k = 9) (Iff.of_eq Nat.beq_eq),
      bif_eq_ite (!k.beq 9 && !k.beq 11 && Nat.blt 0 a) ((k ≠ 9 ∧ k ≠ 11) ∧ 0 < a) (by simp only [Bool.and_eq_true, not_beq_iff, Nat.blt_eq]),
      bif_eq_ite (!k.beq 9 && Nat.blt 0 b) (k ≠ 9 ∧ 0 < b) (by simp only [Bool.and_eq_true, not_beq_iff, Nat.blt_eq]),
      bif_eq_ite (k.beq 10) (k = 10) (Iff.of_eq Nat.beq_eq)]

def invFast (d r v : ℕ) : ℕ :=
  let jd := 364500000 * d / 100000000 + 1
  bif r.beq 0 then jd else
    let z := (100000000 + v + 1) / 2
    let t := 182300000 * d / 100000000 + 1
    natMax (natMax jd (20000000000000000 / r + 1))
           (natMax (t + (10000000000000000 / r + 1)) ((t * 100000000 / z + 1) + (z * 100000000 / r + 1)))

theorem invFast_eq (d r v : ℕ) : invFast d r v = inv d r v := by
  unfold invFast inv
  dsimp only
  have h100 : (100000000 * 100000000 : ℕ) = 10000000000000000 := rfl
  have h200 : (2 * 100000000 * 100000000 : ℕ) = 20000000000000000 := rfl
  cases h : r.beq 0
  · have hne : r ≠ 0 := fun h0 => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr h0))
    simp only [Bool.cond_false, if_neg hne, natMax_eq, jetDegreeN, timesUp, overUp, times, «over», unit, h100, h200]
  · simp only [Bool.cond_true, if_pos (Nat.beq_eq.mp h), jetDegreeN, timesUp, times, unit]

def curvePriceFast (p : Tariff) (w : Span) (k l d v y : ℕ) : Price :=
  let f := p.tax
  bif k.ble 11 then
    let ld := lowDegreeNFast d
    let u := (f.low * reciprocalNFast (f.L₀ * ld)) * 100000000 / ld
    let q := p.projectFast w.rFast ld w.C
    let cap := bif k.beq 9 then w.C else bif k.beq 10 then natMin w.C w.h else w.H
    let top := bif k.beq 9 then 417619641 else 25100000000
    p.directFast w k l u cap top q
  else
    let h := w.H - l / 2
    let n := reciprocalNFast (f.L₂ * d)
    let u :=
      bif k.beq 12 then (f.high * n) * 100000000 / areaCostNFast d
      else bif k.beq 13 then
        10000000000000000 /
          ((f.g₁ * (d * d / 100000000 + 1) / 100000000 + 1) +
           (f.g₂ * (h * h / 100000000 + 1) / 100000000 + 1) +
           (f.g₃ * (d * h / 100000000 + 1) / 100000000 + 1))
      else 0
    let top :=
      bif k.beq 14 && Nat.blt 0 n then
        natMin ((f.d₁ * (d * h / 100000000 + 1) / 100000000 + 1) + (f.d₂ * y / 100000000 + 1)) 25100000000
      else 25100000000
    let q := p.projectFast w.rFast (bif k.beq 12 then 364500000 * d / 100000000 + 1 else invFast d w.rFast v) w.H
    p.directFast w k l u w.H top q

theorem curvePriceFast_eq (p : Tariff) (w : Span) (k l d v y : ℕ) :
    p.curvePriceFast w k l d v y = p.curvePrice w k l d v y := by
  unfold curvePriceFast curvePrice
  dsimp only
  have h100 : (100000000 * 100000000 : ℕ) = 10000000000000000 := rfl
  have h251 : (251 * 100000000 : ℕ) = 25100000000 := rfl
  cases hk11 : k.ble 11
  · have hnot : ¬ k ≤ 11 := fun hle => Bool.false_ne_true (hk11.symm.trans (Nat.ble_eq_true_of_le hle))
    simp only [Bool.cond_false, if_neg hnot, directFast_eq, projectFast_eq, Span.rFast_eq,
      reciprocalNFast_eq, areaCostNFast_eq, invFast_eq, natMin_eq,
      jetDegreeN, timesUp, times, «over», unit, h100, h251]
    rw [min_comm _ 25100000000,
        bif_eq_ite _ (k = 12) (Iff.of_eq Nat.beq_eq),
        bif_eq_ite _ (k = 13) (Iff.of_eq Nat.beq_eq),
        bif_eq_ite _ (k = 14 ∧ 0 < reciprocalN (p.tax.L₂ * d)) (by simp [Nat.beq_eq, Nat.blt_eq]),
        bif_eq_ite _ (k = 12) (Iff.of_eq Nat.beq_eq)]
  · have hle : k ≤ 11 := Nat.ble_eq.mp hk11
    simp only [Bool.cond_true, if_pos hle, directFast_eq, projectFast_eq, Span.rFast_eq,
      lowDegreeNFast_eq, reciprocalNFast_eq, natMin_eq, «over», unit, h251]
    simp only [bif_eq_ite _ (k = 9) (Iff.of_eq Nat.beq_eq),
        bif_eq_ite _ (k = 10) (Iff.of_eq Nat.beq_eq)]

def stripChargeFast (p : Tariff) (a : Bounds) (r i root : ℕ) : ℕ :=
  let C := p.tax.C
  let A := p.tax.A i
  let U := p.tax.U i
  bif (a.z * C * C).ble (A * r * r) then (A * r * r / C + a.z * (C - r * a.tick) - U * r) / 100000000
  else (root - a.z * a.tick - U) * r / 100000000

theorem stripChargeFast_eq (p : Tariff) (a : Bounds) (r i root : ℕ) :
    p.stripChargeFast a r i root = p.stripCharge a r i root := by
  unfold stripChargeFast stripCharge
  dsimp only
  cases h : (a.z * p.tax.C * p.tax.C).ble (p.tax.A i * r * r)
  · have hnot : ¬ a.z * p.tax.C * p.tax.C ≤ p.tax.A i * r * r :=
      fun hle => Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le hle))
    simp [if_neg hnot, unit]
  · simp [if_pos (Nat.ble_eq.mp h), unit]

def axisAmountFast (p : Tariff) (a : Bounds) (r i rt : ℕ) : ℕ :=
  bif a.z.beq 0 then 0 else
    let f := p.tax
    let C := f.C
    let t := a.root * r / 100000000
    let b := bif (a.z * C * C).ble (52152 * r * r * 100000000) && (28 * r).ble C then
        natMax t ((52152 * r * r / 100000000) * 100000000 / C + a.z * (C - 28 * r) / 100000000)
      else t
    let u := bif f.L.ble 68998 && C.ble 1960000000 then natMin f.loss (2090000000 - 280 * r) else f.loss
    let y := bif i.beq 0 then 0 else
      natMin (p.stripChargeFast a r 0 a.first) (p.stripChargeFast a r i rt)
    f.axis * natMax y (b - (u * r / 100000000 + 1)) / 100000000

def axisOfQ (p : Tariff) (w : Span) (a : Bounds) (q : ℕ) : Price :=
  let v := p.hi * 500000
  let g := bif q.beq 0 then a.g else natMax a.g ((a.G * q / 100000000) * 100000000 / v)
  let h := bif q.beq 0 then a.h else
    natMax (natMax a.h ((a.H * q / 100000000) * 100000000 / v)) (p.tax.s * q / 100000000)
  let j := bif q.beq 0 then a.j else natMax a.j ((a.J * q / 100000000) * 100000000 / v)
  let m2 := (2 : ℕ).ble a.mode
  let m0 := a.mode.beq 0
  let meq2 := a.mode.beq 2
  ⟨w.time, q,
   bif m2 then g else 0,
   bif m0 then 0 else h,
   h, j,
   bif m2 then a.G else 0,
   bif m0 then 0 else a.H,
   a.fee,
   bif meq2 then w.g else w.G,
   bif meq2 then w.h else w.H⟩

def axisPriceFast (p : Tariff) (w : Span) (a : Bounds) (i rt : ℕ) : Price :=
  let r := w.rFast
  let q := bif r.beq 0 then 0 else natMin (p.etaFast r) (natMax (p.cartFast r) (p.axisAmountFast a r i rt))
  p.axisOfQ w a q

theorem axisAmountFast_eq (p : Tariff) (a : Bounds) (r i rt : ℕ) :
    p.axisAmountFast a r i rt =
      if a.z = 0 then 0 else
        times p.tax.axis (max (if i = 0 then 0 else min (p.stripCharge a r 0 a.first) (p.stripCharge a r i rt))
          ((if a.z * p.tax.C * p.tax.C ≤ 52152 * r * r * unit ∧ 28 * r ≤ p.tax.C then
              max (times a.root r) («over» (times (52152 * r) r) p.tax.C + times a.z (p.tax.C - 28 * r))
            else times a.root r) -
           timesUp (if p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000 then min p.tax.loss (2090000000 - 280 * r) else p.tax.loss) r)) := by
  unfold axisAmountFast
  dsimp only
  rw [bif_eq_ite (a.z.beq 0) (a.z = 0) (Iff.of_eq Nat.beq_eq)]
  by_cases hz : a.z = 0
  · simp [hz]
  · simp only [if_neg hz]
    unfold «over» timesUp times unit
    simp only [natMax_eq, natMin_eq, stripChargeFast_eq,
        bif_eq_ite ((a.z * p.tax.C * p.tax.C).ble (52152 * r * r * 100000000) && (28 * r).ble p.tax.C)
          (a.z * p.tax.C * p.tax.C ≤ 52152 * r * r * 100000000 ∧ 28 * r ≤ p.tax.C)
          (by simp [Nat.ble_eq]),
        bif_eq_ite (p.tax.L.ble 68998 && p.tax.C.ble 1960000000)
          (p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000) (by simp [Nat.ble_eq]),
        bif_eq_ite (i.beq 0) (i = 0) (Iff.of_eq Nat.beq_eq)]

theorem axisOfQ_eq (p : Tariff) (w : Span) (a : Bounds) (q : ℕ) :
    p.axisOfQ w a q =
      let v := p.hi * 500000
      let g := max a.g («over» (times a.G q) v)
      let h := max (max a.h («over» (times a.H q) v)) (times p.tax.s q)
      let j := max a.j («over» (times a.J q) v)
      ⟨w.time, q, if 2 ≤ a.mode then g else 0, if a.mode = 0 then 0 else h, h, j,
        if 2 ≤ a.mode then a.G else 0, if a.mode = 0 then 0 else a.H, a.fee,
        if a.mode = 2 then w.g else w.G, if a.mode = 2 then w.h else w.H⟩ := by
  unfold axisOfQ
  dsimp only
  have hg : (bif q.beq 0 then a.g else natMax a.g ((a.G * q / 100000000) * 100000000 / (p.hi * 500000))) =
      max a.g («over» (times a.G q) (p.hi * 500000)) := by
    cases h : q.beq 0
    · simp [natMax_eq, «over», times, unit]
    · rw [Nat.beq_eq.mp h]; simp [«over», times, unit]
  have hh : (bif q.beq 0 then a.h else
      natMax (natMax a.h ((a.H * q / 100000000) * 100000000 / (p.hi * 500000))) (p.tax.s * q / 100000000)) =
      max (max a.h («over» (times a.H q) (p.hi * 500000))) (times p.tax.s q) := by
    cases h : q.beq 0
    · simp [natMax_eq, «over», times, unit]
    · rw [Nat.beq_eq.mp h]; simp [«over», times, unit]
  have hj : (bif q.beq 0 then a.j else natMax a.j ((a.J * q / 100000000) * 100000000 / (p.hi * 500000))) =
      max a.j («over» (times a.J q) (p.hi * 500000)) := by
    cases h : q.beq 0
    · simp [natMax_eq, «over», times, unit]
    · rw [Nat.beq_eq.mp h]; simp [«over», times, unit]
  rw [hg, hh, hj]
  simp only [
      bif_eq_ite _ (2 ≤ a.mode) (Iff.of_eq Nat.ble_eq),
      bif_eq_ite _ (a.mode = 0) (Iff.of_eq Nat.beq_eq),
      bif_eq_ite _ (a.mode = 2) (Iff.of_eq Nat.beq_eq)]

theorem axisPriceFast_eq (p : Tariff) (w : Span) (a : Bounds) (i rt : ℕ) :
    p.axisPriceFast w a i rt = p.axisPrice w a i rt := by
  unfold axisPriceFast axisPrice
  dsimp only
  rw [Span.rFast_eq, axisOfQ_eq]
  have hq : (bif w.r.beq 0 then 0 else natMin (p.etaFast w.r) (natMax (p.cartFast w.r) (p.axisAmountFast a w.r i rt))) =
      p.pay w.r (if a.z = 0 then 0 else
        times p.tax.axis (max (if i = 0 then 0 else min (p.stripCharge a w.r 0 a.first) (p.stripCharge a w.r i rt))
          ((if a.z * p.tax.C * p.tax.C ≤ 52152 * w.r * w.r * unit ∧ 28 * w.r ≤ p.tax.C then
              max (times a.root w.r) («over» (times (52152 * w.r) w.r) p.tax.C + times a.z (p.tax.C - 28 * w.r))
            else times a.root w.r) -
           timesUp (if p.tax.L ≤ 68998 ∧ p.tax.C ≤ 1960000000 then min p.tax.loss (2090000000 - 280 * w.r) else p.tax.loss) w.r))) := by
    rw [← axisAmountFast_eq, ← payFast_eq]; rfl
  rw [hq]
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

def Sheet.leafFast (m : Sheet) (p : Part) (k v y : ℕ) : Bool :=
  let w := m.window p
  bif k.ble 3 then
    (m.law.fixedFast k w).earnedFast m.law.hi m.rate
  else bif k.blt 9 then
    let b := m.book p.tag
    let poss :=
      bif b.mode.beq 3 then b.G.ble w.G && b.H.ble w.H && b.J.ble w.H
      else bif b.mode.beq 2 then b.G.ble w.g && b.H.ble w.h && b.J.ble w.C
      else bif b.mode.beq 1 then b.H.ble w.H && b.J.ble w.C
      else b.H.ble w.C && b.J.ble w.C
    !poss ||
      (let r := v % 16
       let q := v / 16
       let leg :=
         (r.beq 0 && q.beq 0) ||
         (Nat.blt 0 r && r.ble 10 &&
          (b.first * b.first).ble (4 * m.law.tax.A 0 * b.z) &&
          (q * q).ble (4 * m.law.tax.A r * b.z) &&
          (w.rFast * b.tick).ble m.law.tax.C)
       leg && (m.law.axisPriceFast w b r q).earnedFast m.law.hi m.rate)
  else
    let d := natMin p.hi (w.capFast k)
    d.blt p.lo ||
      (let leg :=
         let c1 := k.blt 13 || ((100000000 + (119700000 * d / 100000000 + 1)) * 100000000).ble (v * v)
         c1 &&
           (!(k.beq 14) ||
             (let n := reciprocalNFast (m.law.tax.L₂ * d)
              n.beq 0 ||
                (let x := ((d * d / 100000000 + 1) * (w.H - p.lo / 2) / 100000000 + 1) * 100000000 / n + 1
                 let y2 := y * y
                 (x * x * x * 100000000).ble (y2 * y2))))
       leg && (m.law.curvePriceFast w k p.lo d v y).earnedFast m.law.hi m.rate)

theorem Sheet.leafFast_eq (m : Sheet) (p : Part) (k v y : ℕ) :
    m.leafFast p k v y = m.leaf p k v y := by
  unfold Sheet.leafFast Sheet.leaf Sheet.vacant Sheet.legal Sheet.ticket
  dsimp only
  have hearn : ∀ x : Price, x.earnedFast m.law.hi m.rate = m.earned x :=
    fun x => x.earnedFast_eq m.law.hi m.rate
  by_cases hk3 : k ≤ 3
  · have h3 : k.ble 3 = true := Nat.ble_eq_true_of_le hk3
    simp only [h3, Bool.cond_true, if_pos hk3, Bool.false_or, Bool.true_and,
      hearn, Tariff.fixedFast_eq]
  · have h3 : k.ble 3 = false := by
      cases hc : k.ble 3 <;> first | rfl | exact absurd (Nat.ble_eq.mp hc) hk3
    simp only [h3, Bool.cond_false, if_neg hk3]
    by_cases hk9 : k < 9
    · have h9 : k.blt 9 = true := Nat.blt_eq.mpr hk9
      simp only [h9, Bool.cond_true, if_pos hk9, hearn, Tariff.axisPriceFast_eq, Span.rFast_eq]
      have hposs : (bif (m.book p.tag).mode.beq 3 then
          (m.book p.tag).G.ble (m.window p).G && (m.book p.tag).H.ble (m.window p).H && (m.book p.tag).J.ble (m.window p).H
        else bif (m.book p.tag).mode.beq 2 then
          (m.book p.tag).G.ble (m.window p).g && (m.book p.tag).H.ble (m.window p).h && (m.book p.tag).J.ble (m.window p).C
        else bif (m.book p.tag).mode.beq 1 then
          (m.book p.tag).H.ble (m.window p).H && (m.book p.tag).J.ble (m.window p).C
        else (m.book p.tag).H.ble (m.window p).C && (m.book p.tag).J.ble (m.window p).C) =
        (m.book p.tag).possible (m.window p) := by
        unfold Bounds.possible
        by_cases hm3 : (m.book p.tag).mode = 3
        · rw [hm3]; simp only [show Nat.beq 3 3 = true from rfl, Bool.cond_true, if_pos rfl]
          apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, and_assoc]
        · have b3 : (m.book p.tag).mode.beq 3 = false := by
            cases hc : (m.book p.tag).mode.beq 3 <;> first | rfl | exact absurd (Nat.beq_eq.mp hc) hm3
          simp only [b3, Bool.cond_false, if_neg hm3]
          by_cases hm2 : (m.book p.tag).mode = 2
          · rw [hm2]; simp only [show Nat.beq 2 2 = true from rfl, Bool.cond_true, if_pos rfl]
            apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, and_assoc]
          · have b2 : (m.book p.tag).mode.beq 2 = false := by
              cases hc : (m.book p.tag).mode.beq 2 <;> first | rfl | exact absurd (Nat.beq_eq.mp hc) hm2
            simp only [b2, Bool.cond_false, if_neg hm2]
            by_cases hm1 : (m.book p.tag).mode = 1
            · rw [hm1]; simp only [show Nat.beq 1 1 = true from rfl, Bool.cond_true, if_pos rfl]
              apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, and_assoc]
            · have b1 : (m.book p.tag).mode.beq 1 = false := by
                cases hc : (m.book p.tag).mode.beq 1 <;> first | rfl | exact absurd (Nat.beq_eq.mp hc) hm1
              simp only [b1, Bool.cond_false, if_neg hm1]
              apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq, and_assoc]
      rw [hposs]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
        decide_eq_true_eq, sq, and_assoc]
    · have h9 : k.blt 9 = false := by
        cases hc : k.blt 9
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) hk9
      simp only [h9, Bool.cond_false, if_neg hk9]
      have hd : natMin p.hi ((m.window p).capFast k) = m.top p k := by
        rw [natMin_eq, Span.capFast_eq]; rfl
      rw [hd, hearn, Tariff.curvePriceFast_eq]
      apply Bool.eq_iff_iff.mpr
      unfold Tariff.roots
      dsimp only
      rw [reciprocalNFast_eq]
      have hpow2 : v * v = v ^ 2 := by ring
      have hpow34 : ∀ (a b : ℕ), a * a * a * 100000000 ≤ (b * b) * (b * b) ↔ a ^ 3 * unit ≤ b ^ 4 := by
        intro a b
        rw [show a * a * a = a ^ 3 by ring, show (b * b) * (b * b) = b ^ 4 by ring]; rfl
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, hpow2, hpow34,
        timesUp, overUp, times, «over», unit]
      constructor <;> rintro (h1 | ⟨⟨hc1, hc2⟩, he⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨⟨?_, ?_⟩, he⟩
        · intro h13; exact hc1.resolve_left (by omega)
        · intro hk14 hn
          rcases hc2 with hne | (h0 | hle)
          · exact absurd hk14 hne
          · omega
          · exact hle
      · exact Or.inl h1
      · refine Or.inr ⟨⟨?_, ?_⟩, he⟩
        · by_cases h13 : k < 13
          · exact Or.inl h13
          · exact Or.inr (hc1 (by omega))
        · by_cases hk14 : k = 14
          · by_cases hn : reciprocalN (m.law.tax.L₂ * m.top p k) = 0
            · exact Or.inr (Or.inl hn)
            · exact Or.inr (Or.inr (hc2 hk14 (Nat.pos_of_ne_zero hn)))
          · exact Or.inl hk14

def Script.check (m : Sheet) (s : Script) : ℕ → Part → ℕ → Bool
  | 0, _, _ => false
  | n+1, p, i =>
    let c := s.op i
    let t := c % 4
    bif t.beq 0 then m.leafFast p s.kind (c / 4) (s.root i)
    else bif t.beq 1 then
      let a := (p.i + p.j) / 2
      s.check m n {p with j := a} (i + 1) && s.check m n {p with i := a} (i + c / 4)
    else bif s.kind.blt 9 then
      let b := m.book p.tag
      Nat.blt 3 s.kind && !(b.l.beq 0) &&
        s.check m n {p with tag := b.l} (i + 1) && s.check m n {p with tag := b.r} (i + c / 4)
    else
      let h := natMin p.hi ((m.window p).capFast s.kind)
      let a := (p.lo + h) / 2
      s.check m n {p with hi := a} (i + 1) && s.check m n {p with lo := a, hi := h} (i + c / 4)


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
    dsimp only at hc
    cases ht0 : (s.op i % 4).beq 0
    · simp only [ht0, Bool.cond_false] at hc
      cases ht1 : (s.op i % 4).beq 1
      · simp only [ht1, Bool.cond_false] at hc
        have hne1 : s.op i % 4 ≠ 1 :=
          fun h1 => Bool.false_ne_true (ht1.symm.trans (Nat.beq_eq.mpr h1))
        cases hk9 : s.kind.blt 9
        · simp only [hk9, Bool.cond_false, Bool.and_eq_true] at hc
          have hge9 : 9 ≤ s.kind :=
            Nat.le_of_not_lt fun hlt => Bool.false_ne_true (hk9.symm.trans (Nat.blt_eq.mpr hlt))
          have htop : natMin p.hi ((m.window p).capFast s.kind) = m.top p s.kind := by
            rw [natMin_eq, Span.capFast_eq]; rfl
          rw [htop] at hc
          rcases h.branch hp (Or.inr (Or.inl hge9)) (t := s.op i % 4) with hl | hr
          · simp only [Sheet.child, if_neg hne1, if_neg (Nat.not_lt.mpr hge9), Bool.false_eq_true, ite_false] at hl
            exact ih hl hc.1
          · simp only [Sheet.child, if_neg hne1, if_neg (Nat.not_lt.mpr hge9), ite_true] at hr
            exact ih hr hc.2
        · simp only [hk9, Bool.cond_true, Bool.and_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, Nat.blt_eq, Nat.beq_eq] at hc
          have hlt9 : s.kind < 9 := Nat.blt_eq.mp hk9
          rcases h.branch hp (Or.inr (Or.inr ⟨hc.1.1.1, hc.1.1.2⟩)) (t := s.op i % 4) with hl | hr
          · simp only [Sheet.child, if_neg hne1, if_pos hlt9, Bool.false_eq_true, ite_false] at hl
            exact ih hl hc.1.2
          · simp only [Sheet.child, if_neg hne1, if_pos hlt9, ite_true] at hr
            exact ih hr hc.2
      · simp only [ht1, Bool.cond_true, Bool.and_eq_true] at hc
        have heq1 : s.op i % 4 = 1 := Nat.beq_eq.mp ht1
        rcases h.branch hp (Or.inl heq1) (t := s.op i % 4) with hl | hr
        · simp only [Sheet.child, if_pos heq1, Bool.false_eq_true, ite_false] at hl
          exact ih hl hc.1
        · simp only [Sheet.child, if_pos heq1, ite_true] at hr
          exact ih hr hc.2
    · simp only [ht0, Bool.cond_true, Sheet.leafFast_eq] at hc
      simp only [Sheet.leaf, h.occupied hp, Bool.false_or, Bool.and_eq_true] at hc
      exact ⟨_, h.prices p _ _ hp hc.1, hc.2⟩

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
