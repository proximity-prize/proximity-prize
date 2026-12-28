import ProximityPrize.SubmissionLower.PriceRules7112
import ProximityPrize.SubmissionLower.QuinticWind6820
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.AxisBook0
import ProximityPrize.SubmissionLower.AxisBook1
import ProximityPrize.SubmissionLower.AxisBook2
import ProximityPrize.SubmissionLower.AxisBook3
import ProximityPrize.SubmissionLower.AxisBook4
import ProximityPrize.SubmissionLower.PriceAtlas7112

set_option linter.all false
set_option Elab.async false

section UnitRevisedSale
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {e : Entry} {w : Span} {k l u cap top q : ℕ} {p : Tariff} {a : Bounds}

/-- Common constraints for the five possible families of components. -/
structure Component (p : Tariff) (w : Span) (e : Entry) : Prop where
  points : 0 ≤ e.N
  ceiling : e.N ≤ 251
  late : e.t ≤ val w.time
  pay : e.Q ≤ rat 200 p.hi
  control : val p.tax.s * e.Q ≤ e.H
  degree : 0 ≤ e.G
  height : 0 ≤ e.H
  other : 0 ≤ e.J
  half : e.G/2 ≤ e.J

theorem Component.left (c : Component p w e) : 0 ≤ e.g ∧ 0 ≤ e.h := by
  unfold Entry.g Entry.h
  constructor <;> split <;> first | exact c.degree | exact c.height | exact le_rfl

theorem Component.under (c : Component p w e) (hr : val q * e.N ≤ e.Q) :
    val (times p.tax.s q)*e.N ≤ e.H := by
  apply le_trans (mul_le_mul_of_nonneg_right (times_le _ _) c.points)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr (val_nn _)).trans c.control

theorem Component.share (c : Component p w e) (hr : val q * e.N ≤ e.Q) (n : ℕ) :
    val («over» (times n q) (p.hi*500000))*e.N ≤ val n := by
  have hx : e.Q ≤ val (p.hi*500000) := c.pay.trans_eq (by unfold val rat unit;push_cast;ring)
  have hy := mul_le_mul_of_nonneg_left (hr.trans hx) (val_nn n)
  rcases Nat.eq_zero_or_pos (p.hi*500000) with h|h
  · rw [h];simpa [«over»] using val_nn n
  apply le_of_mul_le_mul_right _ (val_pos h)
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right ((over_le _ _).trans (times_le _ _)) c.points)
  rw [mul_assoc]
  exact hy

theorem maximum {n m : ℕ} {b : ℚ} (hz : 0 ≤ e.N)
    (h : val n * e.N ≤ b) (h' : val m * e.N ≤ b) : val (max n m) * e.N ≤ b := by
  rw [val_max,max_mul_of_nonneg _ _ hz]
  exact max_le h h'

structure Curve (p : Tariff) (w : Span) (e : Entry) (k l u cap top q : ℕ) : Prop where
  child : val q * e.N ≤ e.Q
  g : val l ≤ e.G
  h : e.H ≤ val cap
  population : e.N ≤ val top
  under : e.G/2 + val u*e.N ≤ e.H
  jet : k ≠ 9 ∧ k ≠ 11 → e.g = e.G ∧ e.G ≤ val (if k=10 then w.g else w.G)
  front : k ≠ 9 → e.h = e.H ∧ e.H ≤ val (if k=10 then w.h else w.H)

theorem Curve.base (f : Curve p w e k l u cap top q) (c : Component p w e) :
    val (perDegree l u cap top)*e.N ≤ e.G := by
  apply maximum c.points
  · exact (mul_le_mul_of_nonneg_left f.population (val_nn _)).trans ((over_le ..).trans f.g)
  have hl : val u*e.N ≤ val (cap-l/2) := by
    rw [val_ramp]
    apply le_max_of_le_right
    linarith only [f.under,f.h,f.g,val_half l]
  rcases Nat.eq_zero_or_pos (cap-l/2) with he|he
  · rw [he];simpa [«over»] using c.degree
  have hh := ((over_le _ (cap-l/2)).trans (times_le l u)).trans
    (mul_le_mul_of_nonneg_right f.g (val_nn _))
  apply le_of_mul_le_mul_right _ (val_pos he)
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hh c.points)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl c.degree

theorem Curve.covers (f : Curve p w e k l u cap top q) (c : Component p w e) :
    (p.direct w k l u cap top q).Covers e := by
  have hb := f.base c
  have hh : val (max (perDegree l u cap top/2+u) (times p.tax.s q))*e.N ≤ e.H := by
    apply maximum c.points _ (c.under f.child)
    rw [val_add,add_mul]
    have hl := mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
    linarith only [hl,hb,f.under]
  have hb' := mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
  have hx : val l/2 ≤ e.H := by
    linarith only [f.under,f.g,mul_nonneg (val_nn u) c.points]
  refine ⟨c.points,c.late,f.child,?_,?_,hh,?_,?_,?_,?_,?_,?_⟩
  · change val (if k ≠ 9 ∧ k ≠ 11 then perDegree l u cap top else 0)*e.N ≤ e.g
    split
    · exact hb.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if k=9 then 0 else _)*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hh.trans_eq (f.front (by assumption)).1.symm
  · change val (perDegree l u cap top/2)*e.N ≤ e.J
    linarith only [hb',hb,c.half]
  · change val (if (k ≠ 9 ∧ k ≠ 11) ∧ 0 < perDegree l u cap top then l else 0) ≤ e.g
    split
    · rename_i h
      exact f.g.trans_eq (f.jet h.1).1.symm
    simpa using c.left.1
  · simp only [Tariff.direct]
    split
    · rename_i h
      exact ((val_half _).trans hx).trans_eq (f.front h.1).1.symm
    exact val_zero.le.trans c.left.2
  · change e.N ≤ val (251*unit)
    rw [val_whole]; norm_num; exact c.ceiling
  · simp only [Tariff.direct]
    split
    · exact hb.trans (f.jet (by assumption)).2
    simp only [show value 0 = 0 from val_zero,zero_mul]
    exact val_nn _
  · simp only [Tariff.direct]
    split
    · simp only [show value 0 = 0 from val_zero,zero_mul]
      exact val_nn _
    exact hh.trans (f.front (by assumption)).2

structure Axial (p : Tariff) (w : Span) (e : Entry) (a : Bounds) (q : ℕ) : Prop where
  debit : val q * e.N ≤ e.Q
  limit : e.N ≤ val a.fee
  degree : val a.G ≤ e.G
  height : val a.H ≤ e.H
  other : val a.J ≤ e.J
  base : val a.g*e.N ≤ e.G
  front : val a.h*e.N ≤ e.H
  reverse : val a.j*e.N ≤ e.J
  jet : 2 ≤ a.mode → e.g = e.G ∧ e.G ≤ val (if a.mode=2 then w.g else w.G)
  left : a.mode ≠ 0 → e.h = e.H ∧ e.H ≤ val (if a.mode=2 then w.h else w.H)

def ratio (p : Tariff) (n b q : ℕ) := max b («over» (times n q) (p.hi*500000))

def axisFace (p : Tariff) (w : Span) (a : Bounds) (q : ℕ) : Price :=
  let g := ratio p a.G a.g q
  let h := max (ratio p a.H a.h q) (times p.tax.s q)
  let j := ratio p a.J a.j q
  ⟨w.time,q,if 2 ≤ a.mode then g else 0,if a.mode=0 then 0 else h,h,j,
    if 2 ≤ a.mode then a.G else 0,if a.mode=0 then 0 else a.H,a.fee,
    if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else w.H⟩

theorem Axial.face (f : Axial p w e a q) (c : Component p w e) :
    (axisFace p w a q).Covers e := by
  have hb : val (ratio p a.G a.g q)*e.N ≤ e.G :=
    maximum c.points f.base ((c.share f.debit a.G).trans f.degree)
  have hh : val (max (ratio p a.H a.h q) (times p.tax.s q))*e.N ≤ e.H :=
    maximum c.points (maximum c.points f.front ((c.share f.debit a.H).trans f.height))
      (c.under f.debit)
  have hj : val (ratio p a.J a.j q)*e.N ≤ e.J :=
    maximum c.points f.reverse ((c.share f.debit a.J).trans f.other)
  refine ⟨c.points,c.late,f.debit,?_,?_,hh,hj,?_,?_,f.limit,?_,?_⟩
  · change val (if 2 ≤ a.mode then ratio p a.G a.g q else 0)*e.N ≤ e.g
    split
    · exact hb.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if a.mode=0 then 0 else _)*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hh.trans_eq (f.left (by assumption)).1.symm
  · change val (if 2 ≤ a.mode then a.G else 0) ≤ e.g
    split
    · exact f.degree.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if a.mode=0 then 0 else a.H) ≤ e.h
    split
    · simpa using c.left.2
    exact f.height.trans_eq (f.left (by assumption)).1.symm
  · simp only [axisFace]
    split
    · exact hb.trans (f.jet (by assumption)).2
    simp only [show value 0 = 0 from val_zero,zero_mul]
    exact val_nn _
  · simp only [axisFace]
    split
    · simp only [show value 0 = 0 from val_zero,zero_mul]
      exact val_nn _
    exact hh.trans (f.left (by assumption)).2

theorem Axial.covers {i rt : ℕ} (f : Axial p w e a (p.axisPrice w a i rt).q)
    (c : Component p w e) : (p.axisPrice w a i rt).Covers e := f.face c

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

variable {e : Entry} {w : Span} {k l u cap top q : ℕ} {p : Tariff} {a : Bounds}
variable {m : Sheet} {s : Script} {P : ℕ → Prop} {b : QuotePanel}

structure Inputs where
  charge : ℕ
  cap : ℕ
  top : ℕ
  q : ℕ

def numbers (p : Tariff) (w : Span) (k l d v y : ℕ) : Inputs :=
  let f := p.tax
  if k ≤ 11 then
    ⟨«over» (f.low*reciprocalN (f.L₀*lowDegreeN d)) (lowDegreeN d),
      if k=9 then w.C else if k=10 then min w.C w.h else w.H,
      if k=9 then 417619641 else 251*unit,p.project w.r (lowDegreeN d) w.C⟩
  else
    let h := w.H-l/2
    let n := reciprocalN (f.L₂*d)
    let u := if k=12 then «over» (f.high*n) (areaCostN d) else if k=13 then
      «over» unit (timesUp f.g₁ (timesUp d d)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp d h))
      else 0
    let top := if k=14 ∧ 0 < n then min (251*unit)
      (timesUp f.d₁ (timesUp d h)+timesUp f.d₂ y) else 251*unit
    let q := p.project w.r (if k=12 then jetDegreeN d else Tariff.inv d w.r v) w.H
    ⟨u,w.H,top,q⟩

theorem numbers_eq (p : Tariff) (w : Span) (k l d v y : ℕ) :
    let x := numbers p w k l d v y
    p.curvePrice w k l d v y = p.direct w k l x.charge x.cap x.top x.q := by
  by_cases h : k ≤ 11 <;> simp only [numbers,Tariff.curvePrice,h,if_true,if_false]

structure FixedData (p : Tariff) (w : Span) (e : Entry) (k : ℕ) : Prop where
  child : val (p.pay w.r 0) * e.N ≤ e.Q
  proper : k=1 →
    val («over» unit (max 6000000 (timesUp p.tax.proper (w.C+35*unit)))) * e.N ≤ e.H
  second : k=2 → val («over» unit 3030000)*e.N ≤ e.J
  small : k ≠ 1 → k ≠ 2 →
    let x := max w.G w.H + 38*unit
    val («over» unit (timesUp p.tax.curve (timesUp x x))) * e.N ≤ e.H ∧
    e.h = e.H ∧ e.H ≤ val w.H

theorem FixedData.covers (f : FixedData p w e k) (c : Component p w e) :
    (p.fixed k w).Covers e := by
  have hz : val 0*e.N=0 := by simp
  have hv : e.N ≤ val (251*unit) := by rw [val_whole];norm_num;exact c.ceiling
  have he := c.left
  have h₀ := hz.le.trans he.1
  have h₁ := hz.le.trans he.2
  have b := val_zero.le.trans he.1
  have d := val_zero.le.trans he.2
  have n : val 0 * e.N ≤ val 0 := hz.le.trans val_zero.ge
  unfold Tariff.fixed
  dsimp only
  split
  next h => exact ⟨c.points,c.late,f.child,h₀,h₁,f.proper h,hz.le.trans c.other,b,d,hv,n,n⟩
  next h =>
    split
    next h' => exact ⟨c.points,c.late,f.child,h₀,h₁,hz.le.trans c.height,f.second h',b,d,hv,n,n⟩
    next h' =>
      obtain ⟨hm,ha,hb⟩ := f.small h h'
      exact ⟨c.points,c.late,f.child,h₀,hm.trans_eq ha.symm,hm,hz.le.trans c.other,b,d,hv,n,hm.trans hb⟩

def Evaluated (m : Sheet) (u : Part) (k v y : ℕ) (e : Entry) :=
  let w := m.window u
  let p := m.law
  if k ≤ 3 then FixedData p w e k
  else if k < 9 then
    let a := m.book u.tag
    Axial p w e a (p.axisPrice w a (v%16) (v/16)).q
  else
    let x := numbers p w k u.lo (m.top u k) v y
    Curve p w e k u.lo x.charge x.cap x.top x.q

theorem Evaluated.covers {v y : ℕ} {z : Part} (h : Evaluated m z k v y e)
    (c : Component m.law (m.window z) e) : (m.ticket z k v y).Covers e := by
  simp only [Evaluated] at h
  unfold Sheet.ticket
  split_ifs at h ⊢
  · exact h.covers c
  · exact h.covers c
  rw [numbers_eq]
  exact h.covers c

structure Assessment (m : Sheet) (s : Script) (e : Entry) (P : ℕ → Prop) : Prop where
  start : (m.beginAt s).Holds m s.kind P e
  split : ∀ a, 3 < s.kind → s.kind < 9 → P a → (m.book a).l ≠ 0 →
    P (m.book a).l ∨ P (m.book a).r
  cap : ∀ p : Part, p.Holds m s.kind P e → 9 ≤ s.kind → e.G ≤ value ((m.window p).cap s.kind)
  axis : ∀ p : Part, p.Holds m s.kind P e → 3 < s.kind → s.kind < 9 →
    (m.book p.tag).possible (m.window p) = true
  component : ∀ p : Part, p.Holds m s.kind P e → Component m.law (m.window p) e
  rate : ∀ (p : Part) (v y : ℕ), p.Holds m s.kind P e →
    m.legal p s.kind v y = true → Evaluated m p s.kind v y e

theorem Assessment.route (u : Assessment m s e P) : RouteData m s.kind P e :=
  ⟨u.split,u.cap,u.axis,fun x v y hx hy =>
    (u.rate x v y hx hy).covers (u.component x hx)⟩

def QuotePanel.Assessed (p : QuotePanel) (e : Entry) :=
  (0 ≤ e.N ∧ e.N ≤ 251 ∧ e.t ≤ val p.stop ∧ value p.free.q*e.N ≤ e.Q ∧
   0 ≤ e.g ∧ 0 ≤ e.h ∧ 0 ≤ e.H ∧ 0 ≤ e.J) ∨
  ∃ s ∈ p.scripts, ∃ P, Assessment p.sheet s e P

theorem QuotePanel.Assessed.classified (z : b.Assessed e) : b.Classified e := by
  rcases z with ⟨hn,hm,ht,hq,hg,hh,hH,hJ⟩|⟨v,hv,P,hP⟩
  · have hz : val 0*e.N=0 := by simp
    have hv : e.N ≤ val (251*unit) := by rw [val_whole];norm_num;exact hm
    have hh' : val 0*e.N ≤ val 0 := hz.le.trans val_zero.ge
    exact Or.inl ⟨hn,ht,hq,hz.le.trans hg,hz.le.trans hh,hz.le.trans hH,hz.le.trans hJ,
      val_zero.le.trans hg,val_zero.le.trans hh,hv,hh',hh'⟩
  exact Or.inr ⟨v,hv,P,hP.route,hP.start⟩

end Iris71.Certificate.Corridor.Auction
end
end UnitRevisedSale

section UnitFarePoint7112
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000

def Tariff.phase (p : Tariff) : Phase :=
  let f := p.tax
  ⟨f.C,f.L,f.L₀,f.L₂,f.base,f.s,0,0,f.axis,f.loss,f.proper,f.curve⟩

def OpenAt (e : Entry) (r : ℚ) : Prop :=
  val 900000 < e.t ∧ 0 < r ∧ r ≤ e.t - val 215000

def Tariff.limit (p : Tariff) (r : ℚ) :=
  let y := r+val 170000
  y^2*p.goal / max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)

def Tariff.receipt (p : Tariff) (s r : ℚ) := min (p.limit r) (max (p.phase.cart r) s)
def Tariff.Paid (p : Tariff) (e : Entry) (f : ℚ → ℚ) :=
  ∀ r, OpenAt e r → p.receipt (f r) r * e.N ≤ e.Q

def Tariff.Projected (p : Tariff) (e : Entry) (d : ℚ → ℚ) :=
  ∀ c ≥ e.H, p.Paid e (fun r => p.phase.direct r (val 101000000*d r) c)

variable {w : Span} {p : Tariff} {e : Entry} {q d c r : ℕ} {f : ℚ → ℚ}

theorem Span.live (hw : val w.start ≤ e.t) (hr : 0 < w.r) : OpenAt e (val w.r) := by
  have lt : 900000 < w.start := by
    unfold r at hr
    split at hr <;> omega
  refine ⟨(lt_of_not_ge (mt val_le.mp (not_le.mpr lt))).trans_le hw,val_pos hr,?_⟩
  unfold r
  rw [if_neg (not_le.mpr lt)]
  rw [val_ramp,max_eq_right (sub_nonneg.mpr (val_le.mpr (by omega : 215000 ≤ w.start)))]
  exact sub_le_sub hw le_rfl

theorem floor_div (a b : ℕ) : ((a/b:ℕ):ℚ) ≤ (a:ℚ)/b := by
  by_cases hb : b = 0
  · simp [hb]
  apply (le_div_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hb) : (0:ℚ)<b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem Tariff.limit_bound (p : Tariff) (r : ℕ) : val (p.eta r) ≤ p.limit (val r) := by
  let y := r+170000
  let a := y*y*p.goal
  let b := max (p.rect*1000000) (10*p.slope*y+1000000*p.rel)
  change ((a/b:ℕ):ℚ)/100000000 ≤ _
  apply le_trans (div_le_div_of_nonneg_right (floor_div a b) (by norm_num : (0:ℚ) ≤ 100000000))
  have h : (b:ℚ) = max (p.rect/100:ℚ) (10*p.slope*val y+p.rel/100)*100000000 := by
    unfold b
    rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 100000000)]
    unfold val rat unit
    push_cast
    congr 1 <;> ring
  rw [h]
  unfold limit
  rw [← val_add]
  change (a:ℚ) / _ / 100000000 ≤ val y ^ 2 * p.goal / _
  unfold a y val rat unit
  push_cast
  exact le_of_eq (by ring)

theorem Tariff.Paid.local (h : p.Paid e f) (hp : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q)
    (left : val w.start ≤ e.t)
    (guess : OpenAt e (val w.r) → val q ≤ f (val w.r)) :
    val (p.pay w.r q)*e.N ≤ e.Q := by
  rcases Nat.eq_zero_or_pos w.r with he|hr
  · simp [Tariff.pay,he,hq]
  have a := Span.live left hr
  apply le_trans _ (h _ a)
  apply mul_le_mul_of_nonneg_right _ hn
  unfold Tariff.pay Tariff.receipt
  rw [if_neg hr.ne',val_min,val_max]
  exact min_le_min (Tariff.limit_bound p w.r)
    (max_le_max (Phase.cartN_le (P:=p.phase) hp hr) (guess a))

theorem Tariff.Projected.bill (u : p.Projected e f) (hp : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (left : val w.start ≤ e.t)
    (hc : 0 < c) (hh : e.H ≤ val c)
    (hd : OpenAt e (val w.r) → 0 < f (val w.r) ∧ f (val w.r) ≤ val d) :
    val (p.project w.r d c) * e.N ≤ e.Q := by
  apply (u _ hh).local hp hn hq left
  intro ha
  obtain ⟨hl,hr⟩ := hd ha
  exact p.phase.directN_le w.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000

def Span.range (w : Span) : Window := ⟨w.start,w.time,w.G,w.H,w.g,w.h,w.C⟩
def kinds : List ℕ := [1,2,3,4,5,6,7,9,10,11,12,13,14]
def QuotePanel.well (p : QuotePanel) : Bool :=
  let m := p.sheet
  decide (m.tick 0 = 215000 ∧ m.tick m.n = p.stop ∧ 900000 < p.stop ∧ 0 < m.law.tax.C) &&
  kinds.all (fun k => p.scripts.any fun s => decide (s.kind = k))

structure Observed (b : QuotePanel) (e : Entry) : Prop where
  start : val 215000 ≤ e.t
  stop : e.t ≤ val b.stop
  count : 0 ≤ e.N
  ceiling : e.N ≤ 251
  debit : 0 ≤ e.Q
  pay : e.Q ≤ rat 200 b.sheet.law.hi
  control : val b.sheet.law.tax.s * e.Q ≤ e.H
  degree : 0 ≤ e.G
  height : 0 ≤ e.H
  other : 0 ≤ e.J
  low : e.G/2 ≤ e.H
  half : e.G/2 ≤ e.J
  plain : b.sheet.law.Paid e (fun _ => 0)
  rows : ∀ j ≤ b.sheet.n, e.t ≤ val (b.sheet.tick j) →
    let w := b.sheet.row j
    e.sG ≤ val w.G ∧ e.sH ≤ val w.H ∧ e.sJ ≤ val w.H ∧ e.g ≤ val w.g ∧
    e.h ≤ val w.h ∧ e.H ≤ val w.C ∧ e.J ≤ val w.C

variable {b : QuotePanel} {e : Entry} {s : Script} {k : ℕ} {x : Part} {P : ℕ → Prop}

theorem QuotePanel.setup (h : b.well = true) :
    b.sheet.tick 0 = 215000 ∧ b.sheet.tick b.sheet.n = b.stop ∧
    900000 < b.stop ∧ 0 < b.sheet.law.tax.C := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem QuotePanel.script (h : b.well = true) (hk : k ∈ kinds) : ∃ s ∈ b.scripts, s.kind = k := by
  obtain ⟨s,hs,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k hk)
  exact ⟨s,hs,of_decide_eq_true he⟩

theorem Observed.window (h : Observed b e) (u : x.Holds b.sheet k P e) :
    (b.sheet.window x).range.Inside e := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := h.rows _ u.stop u.after
  exact ⟨u.before,u.after,a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩

theorem Observed.component (h : Observed b e) (u : x.Holds b.sheet k P e) :
    Component b.sheet.law (b.sheet.window x) e :=
  ⟨h.count,h.ceiling,u.after,h.pay,h.control,h.degree,h.height,h.other,h.half⟩

theorem Observed.last (h : Observed b e) (a : b.well = true) (t : e.t = val b.stop) :
    b.Assessed e := by
  let w : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
  have u := a
  obtain ⟨_,_,hl,hp⟩ := QuotePanel.setup u
  have hq := h.plain.local (w:=w) (q:=0) hp h.count h.debit t.ge (fun _ => val_zero.le)
  have hr : w.r = b.stop-215000 := if_neg (not_le.mpr hl)
  rw [hr] at hq
  have hg : 0 ≤ e.g := by unfold Entry.g;split <;> first | exact h.degree | exact le_rfl
  have hh : 0 ≤ e.h := by unfold Entry.h;split <;> first | exact h.height | exact le_rfl
  refine Or.inl ⟨h.count,h.ceiling,h.stop,?_,hg,hh,h.height,h.other⟩
  simp only [QuotePanel.free]
  exact hq

def FixedCase (p : Tariff) (e : Entry) (k : ℕ) : Prop :=
  (k=1 → ∀ x ≥ e.H, e.N ≤ p.phase.smallFee x*e.H) ∧
  (k=2 → e.N ≤ val 3030000*e.J) ∧
  (k ≠ 1 → k ≠ 2 → (e.family = .front ∨ e.family = .full) ∧
    ∀ x ≥ e.sG, e.sH ≤ x → e.N ≤ p.phase.curveFee x*e.H)

theorem Observed.fixed (h : Observed b e) (a : b.well = true)
    (u : x.Holds b.sheet k P e) (f : FixedCase b.sheet.law e k) :
    FixedData b.sheet.law (b.sheet.window x) e k := by
  let w := (b.sheet.window x).range
  have hw : w.Inside e := h.window u
  have hp := (QuotePanel.setup a).2.2.2
  refine ⟨h.plain.local (w:=b.sheet.window x) hp h.count h.debit u.before (fun _ => val_zero.le),?_,?_,?_⟩
  · intro hk
    exact inverse_charge h.height ((f.1 hk _ hw.front).trans
      (mul_le_mul_of_nonneg_right (b.sheet.law.phase.smallN_bound w) h.height))
  · intro hk
    exact inverse_charge h.other (f.2.1 hk)
  intro h₁ h₂
  obtain ⟨hf,he⟩ := f.2.2 h₁ h₂
  have hg := hw.G.trans (val_le.mpr (le_max_left w.G w.H))
  have hh := hw.H.trans (val_le.mpr (le_max_right w.G w.H))
  have hsmall := (he _ hg hh).trans
    (mul_le_mul_of_nonneg_right (b.sheet.law.phase.curveN_bound w) h.height)
  refine ⟨inverse_charge h.height hsmall,?_,?_⟩
  · rcases hf with u|u <;> simp [Entry.h,u,Family.useH]
  have hs := hw.H
  rcases hf with v|v <;> simpa [Entry.sH,v,Family.strongH,w,Span.range] using hs

theorem Observed.minor (h : Observed b e) (a : b.well = true)
    (hk : k ∈ kinds) (hu : k ≤ 3) (f : FixedCase b.sheet.law e k) : b.Assessed e := by
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hk
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ v => h.component v
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  exact h.fixed a hw f

theorem Observed.small (h : Observed b e) (a : b.well = true)
    (f : Small b.sheet.law.phase e) : b.Assessed e := by
  cases f with
  | front hf he => exact h.minor (k:=1) a (by decide) (by decide) ⟨fun _ => he,by simp,by simp⟩
  | back hf he => exact h.minor (k:=2) a (by decide) (by decide) ⟨by simp,fun _ => he,by simp⟩
  | proper hf he => exact h.minor (k:=3) a (by decide) (by decide) ⟨by simp,by simp,fun _ _ => ⟨hf,he⟩⟩

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r : ℕ}

def Tax.lowRate (f : Tax) (x : ℚ) := f.low*reciprocal (f.L₀*lowDegree x) / lowDegree x
def Tax.highRate (f : Tax) (x : ℚ) := f.high*reciprocal (f.L₂*x) / areaCost x
def Tax.graphCost (f : Tax) (x z : ℚ) :=
  val f.g₁*x^2 + val f.g₂*z^2 + val f.g₃*(x*z)
def Tax.graphN (f : Tax) (g h : ℕ) :=
  timesUp f.g₁ (timesUp g g)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp g h)

theorem Tax.low_bound (f : Tax) (g : ℕ) :
    val («over» (f.low*reciprocalN (f.L₀*lowDegreeN g)) (lowDegreeN g)) ≤ f.lowRate (val g) := by
  unfold lowRate
  apply (le_div_iff₀ (lowDegree_pos _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply reciprocalN_le
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)

theorem Tax.high_bound (f : Tax) (g : ℕ) :
    val («over» (f.high*reciprocalN (f.L₂*g)) (areaCostN g)) ≤ f.highRate (val g) := by
  have hh : 0 < areaCost (val g) := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have := val_nn 1330000000
    positivity
  unfold highRate
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (reciprocalN_le (val_scale _ _).ge) (Nat.cast_nonneg _)

theorem Tax.graph_bound (f : Tax) (g h : ℕ) :
    f.graphCost (val g) (val h) ≤ val (f.graphN g h) := by
  unfold graphCost graphN
  rw [val_add,val_add,sq,sq]
  exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)

theorem Tax.graph_price (f : Tax) (g h : ℕ) (hc : 0 < f.g₁) (hg : 0 < val g) :
    val («over» unit (f.graphN g h)) ≤ 1 / f.graphCost (val g) (val h) := by
  have hh : 0 < f.graphCost (val g) (val h) := by
    unfold graphCost
    have h₀ := val_pos hc
    have h₁ := val_nn f.g₂
    have h₂ := val_nn f.g₃
    have h₃ := val_nn h
    positivity
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (f.graph_bound g h) (val_nn _))
  exact (over_le _ _).trans_eq val_unit

def Tariff.Sleeping (p : Tariff) (e : Entry) :=
  ∀ x ≥ e.G, ∀ z ≥ e.J-e.G/2, 0 < reciprocal (p.tax.L₂*x) →
    ∀ y ≥ 0, (x^2*z/reciprocal (p.tax.L₂*x))^3 ≤ y^4 →
      e.N ≤ val p.tax.d₁*x*z + val p.tax.d₂*y

theorem Tariff.Sleeping.ceiling (h₀ : p.Sleeping e) (hn : e.N ≤ 251)
    (hg : e.G ≤ val g) (hh : e.J-e.G/2 ≤ val h)
    (hu : 0 < p.phase.recN g → (p.phase.argument g h)^3*unit ≤ y^4) :
    e.N ≤ val (if 0 < reciprocalN (p.tax.L₂*g) then min (251*unit)
      (timesUp p.tax.d₁ (timesUp g h)+timesUp p.tax.d₂ y) else 251*unit) := by
  have hl : e.N ≤ val (251*unit) := by rw [val_whole];norm_num;exact hn
  split
  next hp =>
    rw [val_min,val_add]
    refine le_min hl ?_
    have hx := (val_pos hp).trans_le (p.phase.recN_bound _)
    have hy := root_bound (hu hp)
    have ht : (val g ^ 2 * val h / reciprocal (p.phase.L₂ * val g)) ^ 3 ≤ val y ^ 4 :=
      (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
        (p.phase.argument_bound _ _ hp) _).trans hy
    apply le_trans (h₀ _ hg _ hh hx _ (val_nn y) ht)
    rw [mul_assoc]
    exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
  exact hl

def offset (v : ℕ) := (unit+v+1)/2
def inverseDegree (x r z : ℚ) :=
  let t := val 182300000*x
  max (max (jetDegree x) (2/r)) (max (t+1/r) (t/z+z/r))

theorem offset_bound (v : ℕ) : 1+val v ≤ 2*val (offset v) := by
  have hle : unit+v ≤ 2*offset v := by unfold offset;omega
  have hq := val_le.mpr hle
  rw [val_scale,val_add,val_unit] at hq
  norm_num at hq
  exact hq

theorem inverseDegree_bound (g v : ℕ) (hr : 0 < r) :
    inverseDegree (val g) (val r) (val (offset v)) ≤ val (Tariff.inv g r v) := by
  have hz : 0 < offset v := by unfold offset unit;omega
  have ht := le_timesUp 182300000 g
  have a := div_over (2*unit) hr
  rw [val_whole] at a
  norm_num at a
  have b := div_over unit hr
  rw [val_unit] at b
  unfold inverseDegree Tariff.inv
  rw [if_neg hr.ne',val_max,val_max,val_max,val_add,val_add]
  exact max_le_max (max_le_max (jetDegreeN_bound g) a)
    (max_le_max (add_le_add ht b) (add_le_add
      ((div_le_div_of_nonneg_right ht (val_nn _)).trans (div_over _ hz)) (div_over _ hr)))

def Tariff.Large (p : Tariff) (e : Entry) :=
  ∀ x ≥ e.G, ∀ z ≥ 1, 1 + val 119700000*x ≤ (2*z-1)^2 →
    p.Projected e (fun r => inverseDegree x r z)

theorem Tariff.Large.bill (u : p.Large e)
    (hp : 0 < p.tax.C) (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (hw : val w.start ≤ e.t)
    (hc : 0 < w.H) (hh : e.H ≤ val w.H) (hg : e.G ≤ val g) (hx : 0 < val g)
    (hv : (unit+timesUp 119700000 g)*unit ≤ v^2) :
    val (p.project w.r (Tariff.inv g w.r v) w.H)*e.N ≤ e.Q := by
  have hs : 1+val 119700000*val g ≤ val v^2 :=
    Step.large_bound (a:=⟨g,v,0⟩) (decide_eq_true hv)
  have h₀ := offset_bound v
  have h₁ : 1 ≤ val v := by
    have hh := mul_nonneg (val_nn 119700000) hx.le
    nlinarith only [hh,hs,val_nn v]
  have h₂ : 1 ≤ val (offset v) := by linarith only [h₀,h₁]
  have h₃ := hs.trans (pow_le_pow_left₀ (val_nn v)
    (show val v ≤ 2*val (offset v)-1 by linarith only [h₀]) 2)
  apply (u _ hg _ h₂ h₃).bill hp hn hq hw hc hh
  intro ha
  have hr : 0 < w.r := Nat.pos_of_ne_zero fun h => ha.2.1.ne' (by rw [h,val_zero])
  refine ⟨?_,inverseDegree_bound g v hr⟩
  exact (jetDegree_pos hx).trans_le ((le_max_left _ _).trans (le_max_left _ _))
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2800000
set_option maxRecDepth 31000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r k : ℕ}
variable {t : Part} {P : ℕ → Prop}

def face (k : ℕ) : Dual.Family := if k=9 then .base else if k=10 then .weak else
  if k=11 then .front else .full

structure Profile (p : Tariff) (e : Entry) (k : ℕ) : Prop where
  first : 9 ≤ k
  last : k ≤ 14
  kind : e.family = face k
  minDegree : val 15000000 ≤ e.G
  low : k ≤ 11 → ∀ x ≥ e.G, e.G/2 + p.tax.lowRate x * e.N ≤ e.H
  cheap : k = 9 → e.N ≤ val 417619641
  plane : k = 12 → ∀ x ≥ e.G, e.G/2 + p.tax.highRate x * e.N ≤ e.H
  graph : k = 13 → 0 < p.tax.g₁ ∧
    ∀ x ≥ e.G, ∀ z ≥ e.H-e.G/2, e.G/2 + (1 / p.tax.graphCost x z) * e.N ≤ e.H
  dormant : k = 14 → p.Sleeping e
  lowPaid : k ≤ 11 → ∀ x ≥ e.G, p.Projected e (fun _ => lowDegree x)
  properPaid : k = 12 → ∀ x ≥ e.G, p.Projected e (fun _ => jetDegree x)
  large : 13 ≤ k → p.Large e

theorem Profile.jet (u : Profile p e k) (a : w.range.Inside e) (ha : k ≠ 9 ∧ k ≠ 11) :
    e.g = e.G ∧ e.G ≤ val (if k=10 then w.g else w.G) := by
  by_cases hb : k=10
  · have hk : e.family = .weak := u.kind.trans (by rw [hb];rfl)
    have he : e.g=e.G := by simp [Entry.g,hk,Family.useG]
    rw [if_pos hb]
    exact ⟨he,he.ge.trans a.g⟩
  have hk : e.family = .full := u.kind.trans (by simp [face,ha.1,ha.2,hb])
  have he : e.sG=e.G := by simp [Entry.sG,hk,Family.strongG]
  rw [if_neg hb]
  exact ⟨by simp [Entry.g,hk,Family.useG],he.ge.trans a.G⟩

theorem Profile.front (u : Profile p e k) (a : w.range.Inside e) (ha : k ≠ 9) :
    e.h = e.H ∧ e.H ≤ val (if k=10 then w.h else w.H) := by
  by_cases hb : k=10
  · have hk : e.family = .weak := u.kind.trans (by rw [hb];rfl)
    have he : e.h=e.H := by simp [Entry.h,hk,Family.useH]
    rw [if_pos hb]
    exact ⟨he,he.ge.trans a.h⟩
  rw [if_neg hb]
  have aux : e.h=e.H ∧ e.sH=e.H := by
    have ht := u.kind
    unfold face at ht
    rw [if_neg ha, if_neg hb] at ht
    split at ht <;> simp [Entry.h,Entry.sH,ht,Family.useH,Family.strongH]
  exact ⟨aux.1,aux.2.ge.trans a.H⟩

theorem Profile.back (u : Profile p e k) (a : w.range.Inside e) (ha : 12 ≤ k) :
    e.J ≤ val w.H := by
  have hk : e.family = .full := u.kind.trans (by
    simp only [face];split_ifs <;> first | rfl | omega)
  have he : e.sJ=e.J := by simp [Entry.sJ,hk,Family.strongJ]
  exact he.ge.trans a.J

theorem Profile.cap (u : Profile p e k) (a : w.range.Inside e) (lo : e.G/2 ≤ e.H) :
    e.G ≤ val (w.cap k) := by
  have twice {d : ℕ} (hh : e.H ≤ val d) : e.G ≤ val (2*d) := by
    rw [val_scale];norm_num;linarith only [lo,hh]
  unfold Span.cap
  split
  · exact twice a.front
  next h =>
    have hh := (u.front a h).2
    have hv := u.jet a
    split
    next ht => simpa only [if_pos ht] using (hv ⟨h,by omega⟩).2
    next ht =>
      rw [if_neg ht] at hh
      split
      · exact twice hh
      next hc =>
        rw [val_min]
        exact le_min (by simpa only [if_neg ht] using (hv ⟨h,hc⟩).2) (twice hh)

theorem Profile.paid (u : Profile p e k) (a : w.range.Inside e) (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q)
    (lo : e.G/2 ≤ e.H) (hp : 0 < p.tax.C) (hg : e.G ≤ val g)
    (legal : p.roots w k l g v y = true) :
    val (numbers p w k l g v y).q*e.N ≤ e.Q := by
  have ht : 0 < e.G := (val_pos (by decide : 0 < 15000000)).trans_le u.minDegree
  have hc : 0 < e.H := (half_pos ht).trans_le lo
  have pos {n : ℕ} (he : e.H ≤ val n) : 0 < n :=
    Nat.pos_of_ne_zero fun h => (hc.trans_le he).ne' (by rw [h,val_zero])
  have hx : 0 < val g := ht.trans_le hg
  unfold numbers
  dsimp only
  split
  next hw =>
    apply (u.lowPaid hw _ hg).bill hp hn hq a.left (pos a.front) a.front
    exact fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩
  next hw =>
    have hh := (u.front a (by omega)).2
    rw [if_neg (by omega : k ≠ 10)] at hh
    by_cases he : k = 12
    · simp only [if_pos he]
      apply (u.properPaid he _ hg).bill hp hn hq a.left (pos hh) hh
      exact fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩
    have hr : 13 ≤ k := by omega
    simp only [Tariff.roots,decide_eq_true_eq] at legal
    simp only [if_neg he]
    exact (u.large hr).bill hp hn hq a.left (pos hh) hh hg hx (legal.1 hr)

theorem Profile.height (u : Profile p e k) (a : w.range.Inside e) :
    e.H ≤ val (numbers p w k l g v y).cap := by
  by_cases ht : k=9
  · simp only [numbers,if_pos (show k≤11 by omega),if_pos ht];exact a.front
  have hh := (u.front a ht).2
  by_cases he : k=10
  · rw [if_pos he] at hh
    simp only [numbers,if_pos (show k≤11 by omega),if_neg ht,if_pos he,val_min]
    exact le_min a.front hh
  rw [if_neg he] at hh
  unfold numbers
  dsimp only
  split <;> simp only [if_neg ht,if_neg he] <;> exact hh

theorem Profile.count (u : Profile p e k) (a : w.range.Inside e) (hn : e.N ≤ 251)
    (hl : val l ≤ e.G) (hg : e.G ≤ val g) (hs : e.G/2 ≤ e.J)
    (legal : p.roots w k l g v y = true) : e.N ≤ val (numbers p w k l g v y).top := by
  have ht : e.N ≤ val (251*unit) := by rw [val_whole];norm_num;exact hn
  by_cases hq : k = 14
  · have hh := (floor_half hl hs (u.back a (by omega))).2
    simp only [Tariff.roots,decide_eq_true_eq] at legal
    have h := (u.dormant hq).ceiling hn hg hh (y:=y) (legal.2 hq)
    simpa only [numbers, if_neg (show ¬14≤11 by decide),hq, true_and] using h
  by_cases he : k=9
  · simp only [numbers, if_pos (show k≤11 by omega),if_pos he]
    exact u.cheap he
  unfold numbers
  dsimp only
  split <;> simp only [he,hq,false_and,if_false] <;> exact ht
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 31000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r k : ℕ}
variable {t : Part} {P : ℕ → Prop}

theorem Profile.cost (u : Profile p e k) (a : w.range.Inside e) (hn : 0 ≤ e.N)
    (hl : val l ≤ e.G) (hg : e.G ≤ val g) (hs : e.G/2 ≤ e.H) :
    e.G/2 + val (numbers p w k l g v y).charge*e.N ≤ e.H := by
  have aux {q : ℕ} {x : ℚ} (h : val q ≤ x) (he : e.G/2 + x*e.N ≤ e.H) :
      e.G/2 + val q * e.N ≤ e.H :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hn)).trans he
  unfold numbers
  dsimp only
  split
  next hw => exact aux (p.tax.low_bound g) (u.low hw _ hg)
  next hw =>
    split
    next ha => exact aux (p.tax.high_bound g) (u.plane ha _ hg)
    split
    next ht =>
      obtain ⟨hp,hb⟩ := u.graph ht
      have hh := (u.front a (by omega)).2
      rw [if_neg (by omega : k ≠ 10)] at hh
      have hx := ((val_pos (by decide : 0 < 15000000)).trans_le u.minDegree).trans_le hg
      exact aux (p.tax.graph_price g _ hp hx) (hb _ hg _ (floor_half hl hs hh).2)
    simpa using hs

theorem Observed.direct (h : Observed b e) (a : b.well = true)
    (u : Profile b.sheet.law e k) (ht : t.Holds b.sheet k P e)
    (legal : b.sheet.legal t k v y = true) : Evaluated b.sheet t k v y e := by
  let w := b.sheet.window t
  have hw : w.range.Inside e := h.window ht
  have hk := u.first
  have h₀ : ¬ k ≤ 3 := by omega
  have h₁ : ¬ k < 9 := by omega
  have hg : e.G ≤ val (b.sheet.top t k) := by
    unfold Sheet.top
    rw [val_min]
    exact le_min (ht.far hk) (u.cap hw h.low)
  simp only [Sheet.legal,if_neg h₀,if_neg h₁] at legal
  simp only [Evaluated,if_neg h₀,if_neg h₁]
  exact ⟨u.paid hw h.count h.debit h.low (QuotePanel.setup a).2.2.2 hg legal,
    ht.near hk,u.height hw,u.count hw h.ceiling (ht.near hk) hg h.half legal,
    u.cost hw h.count (ht.near hk) hg h.low,u.jet hw,u.front hw⟩

theorem Observed.profile (h : Observed b e) (a : b.well = true)
    (u : Profile b.sheet.law e k) : b.Assessed e := by
  have hk := u.first
  have hl := u.last
  have hmem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hmem
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · have hc := (h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
    have hh : e.G ≤ val (2*(b.sheet.row b.sheet.n).C) := by
      rw [val_scale];norm_num;linarith only [hc,h.low]
    exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun _ => u.minDegree,fun _ => hh⟩
  · intro i _ h';omega
  · exact fun _ v _ => u.cap (h.window v) h.low
  · intro t _ _ ht;omega
  · exact fun _ v => h.component v
  exact fun _ _ _ hw he => h.direct a u hw he

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {a : Bounds} {p : Tariff} {A z tick U v n C i : ℕ} {r d : ℚ}

def axisCost (A z : ℚ) (tick : ℕ) (r d : ℚ) := A*r/d + z*r*max 0 (d-tick)

theorem supportLine {a x t b : ℚ} (h : (x+t*b)^2 ≤ 4*a*b) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hr : 0 < r) (hd : 0 < d) : x*r ≤ a*r/d + b*r*max 0 (d-t) := by
  have hu : (x+t*b)*d ≤ a + b*d^2 := by
    by_cases hz : a = 0
    · rw [hz] at h ⊢
      have h₀ : x+t*b ≤ 0 := by nlinarith only [h]
      exact (mul_nonpos_of_nonpos_of_nonneg h₀ hd.le).trans (by positivity)
    by_contra! hlt
    have hp := mul_pos (mul_pos (by norm_num : (0:ℚ) <4) (lt_of_le_of_ne ha (Ne.symm hz))) (sub_pos.mpr hlt)
    linarith only [hp,mul_le_mul_of_nonneg_right h (sq_nonneg d),
      sq_nonneg ((x+t*b)*d-2*a)]
  have hz : x ≤ a/d + b*max 0 (d-t) := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_max_right (0 : ℚ) (d-t)) hb))
    field_simp
    linarith only [hu]
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hz hr.le]

theorem endLine {a b t c : ℚ} (hb : 0 ≤ b) (hc : 0 < c)
    (hr : 0 < r) (hd : 0 < d) (he : d*r ≤ c) (hz : b*c^2 ≤ a*r^2) :
    a*r*r/c + b*(c-t*r) ≤ a*r/d+b*r*max 0 (d-t) := by
  have h₁ : b*d*c ≤ a*r := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hz,mul_le_mul_of_nonneg_left he (mul_nonneg hb hc.le)]
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (d-t)) (mul_nonneg hb hr.le)))
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁)]

theorem clampSub {a b : ℕ} {x y : ℚ} (hx : val a ≤ x) (hy : y ≤ val b) :
    val ((a-b)/unit) ≤ max 0 ((x-y)/unit) := by
  have h := floor_div (a-b) unit
  have k : val ((a-b)/unit) ≤ val (a-b)/unit := by
    unfold val rat
    exact div_le_div_of_nonneg_right h unit_q.le
  refine k.trans ?_
  rw [val_ramp]
  rcases le_total 0 (val a-val b) with u|u
  · rw [max_eq_right u]
    exact le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub hx hy) unit_q.le)
  rw [max_eq_left u,zero_div]
  exact le_max_left _ _

theorem stripEndpoint (ha : z*C*C ≤ A*n*n) (ht : n*tick ≤ C) (hc : 0 < C)
    (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val C) :
    val ((A*n*n/C + z*(C-n*tick) - U*n)/unit) ≤
      max 0 (axisCost (val A) (val z) tick (val n) d - val U*val n) := by
  have hz : val z * (val C)^2 ≤ val A*(val n)^2 := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr ha
    push_cast at hh
    unfold val rat unit
    linarith only [hh]
  have hw := endLine (t:=(tick:ℚ)) (val_nn z) (val_pos hc) hr hd he hz
  have hx := floor_div (A*n*n) C
  push_cast at hx
  have ht' := Nat.cast_sub (R:=ℚ) ht
  have hh : val (A*n*n/C + z*(C-n*tick)) ≤
      (val A * val n * val n / val C + val z*(val C-tick*val n))*unit := by
    unfold val rat unit
    rw [Nat.cast_add,Nat.cast_mul,ht',Nat.cast_mul]
    apply le_trans (div_le_div_of_nonneg_right (add_le_add hx le_rfl) (by norm_num : (0:ℚ) ≤ 100000000))
    exact le_of_eq (by ring)
  have hu : val U*val n*unit = val (U*n) := by unfold val rat unit;push_cast;ring
  apply le_trans (clampSub hh hu.le)
  rw [← sub_mul,mul_div_cancel_right₀ _ unit_q.ne']
  exact max_le_max le_rfl (sub_le_sub hw le_rfl)

theorem stripTangent (hv : v^2 ≤ 4*A*z) (hr : 0 < val n) (hd : 0 < d) :
    val ((v-z*tick-U)*n/unit) ≤
      max 0 (axisCost (val A) (val z) tick (val n) d - val U*val n) := by
  have hh : (val v - tick*val z + tick*val z)^2 ≤ 4*val A*val z := by
    rw [sub_add_cancel]
    have h := Nat.cast_le (α:=ℚ) |>.mpr hv
    push_cast at h
    unfold val rat unit
    linarith only [h]
  have ht := supportLine hh (val_nn z) (val_nn A) hr hd
  rcases le_total v (z*tick+U) with h|h
  · rw [Nat.sub_sub,Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,val_zero]
    exact le_max_left _ _
  rw [Nat.sub_sub]
  apply le_trans (times_le (v-(z*tick+U)) n)
  rw [val_sub h,val_add,mul_comm z tick,val_scale]
  apply le_max_of_le_right
  unfold axisCost
  linarith only [ht]

theorem stripPrice (hc : 0 < p.tax.C) (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val p.tax.C)
    (ht : n*a.tick ≤ p.tax.C) (hv : v^2 ≤ 4*p.tax.A i*a.z) :
    val (p.stripCharge a n i v) ≤ max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick (val n) d -
       val (p.tax.U i)*val n) := by
  unfold Tariff.stripCharge
  dsimp only
  split
  · exact stripEndpoint (by assumption) ht hc hr hd he
  exact stripTangent hv hr hd

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

variable {a : Bounds} {p : Tariff} {C n i t : ℕ} {d : ℚ}
def Bounds.square (a : Bounds) := (a.root+a.tick*a.z)^2 ≤ 4*52152*a.z*unit
def Bounds.base (a : Bounds) (C n : ℕ) :=
  let t := times a.root n
  if a.z*C*C ≤ 52152*n*n*unit ∧ 28*n ≤ C then
      max t («over» (times (52152*n) n) C+times a.z (C-28*n)) else t

theorem wholeBase (a : Bounds) (hs : a.square) (ht : a.tick ≤ 28)
    (hc : 0 < C) (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val C) :
    val (a.base C n) ≤ axisCost 52152 (val a.z) a.tick (val n) d := by
  have hh : (val a.root+a.tick*val a.z)^2 ≤ 4*52152*val a.z := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr hs
    push_cast at hh
    unfold val rat unit
    unfold unit at hh
    norm_num at hh ⊢
    field_simp
    linarith only [hh]
  have h₀ := (times_le _ _).trans (supportLine hh (val_nn a.z) (by norm_num) hr hd)
  unfold Bounds.base
  dsimp only
  split
  next h =>
    rw [val_max,val_add]
    apply max_le h₀
    have hz : val a.z * (val C)^2 ≤ 52152*(val n)^2 := by
      have hv := Nat.cast_le (α:=ℚ) |>.mpr h.1
      unfold unit at hv
      push_cast at hv
      unfold val rat unit
      linarith only [hv]
    apply le_trans _ (endLine (t:=a.tick) (val_nn a.z) (val_pos hc) hr hd he hz)
    apply add_le_add
    · apply le_trans (over_div _ hc)
      apply div_le_div_of_nonneg_right _ (val_nn _)
      have hh := times_le (52152*n) n
      rw [val_scale] at hh
      norm_num at hh
      exact hh
    have hu := times_le a.z (C-28*n)
    rw [val_sub h.2,val_scale] at hu
    apply hu.trans
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hr.le)) (val_nn _)
  exact h₀

def Tax.lossAt (f : Tax) (r : ℚ) :=
  if f.L ≤ 68998 ∧ f.C ≤ 1960000000 then min (val f.loss) (max 0 (209/10-280*r))
  else val f.loss
def Tax.lossN (f : Tax) (n : ℕ) :=
  if f.L ≤ 68998 ∧ f.C ≤ 1960000000 then min f.loss (2090000000-280*n) else f.loss
theorem Tax.lossN_val (f : Tax) (n : ℕ) : val (f.lossN n) = f.lossAt (val n) := by
  unfold lossN lossAt
  split
  · rw [val_min,val_ramp,val_scale]
    norm_num [val,unit,rat]
  rfl

def Tariff.support (p : Tariff) (a : Bounds) (i : ℕ) (r d : ℚ) :=
  max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick r d - val (p.tax.U i)*r)

def Tariff.lower (p : Tariff) (a : Bounds) (i : ℕ) (r d : ℚ) :=
  val p.tax.axis * max (min (p.support a 0 r d) (p.support a i r d))
    (max 0 (axisCost 52152 (val a.z) a.tick r d - p.tax.lossAt r * r))

def Tariff.more (p : Tariff) (a : Bounds) (n i t : ℕ) :=
  if a.z=0 then 0 else
    let y := if i = 0 then 0 else min (p.stripCharge a n 0 a.first) (p.stripCharge a n i t)
    times p.tax.axis (max y (a.base p.tax.C n-timesUp (p.tax.lossN n) n))

def Safe (p : Tariff) (a : Bounds) (n i t : ℕ) :=
  i=0 ∨ (i ≤ 10 ∧ a.first^2 ≤ 4*p.tax.A 0*a.z ∧ t^2 ≤ 4*p.tax.A i*a.z ∧
    n*a.tick ≤ p.tax.C)

theorem Tariff.more_bound (hs : a.square) (ht : a.tick ≤ 28) (hc : 0 < p.tax.C)
    (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val p.tax.C) (ok : Safe p a n i t) :
    val (p.more a n i t) ≤ p.lower a (max 1 i) (val n) d := by
  unfold more lower
  split
  · rw [val_zero]
    exact mul_nonneg (val_nn _) ((le_max_left _ _).trans (le_max_right _ _))
  dsimp only
  apply le_trans (times_le _ _)
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  rw [val_max,val_ramp]
  apply max_le_max
  · split
    · rw [val_zero]
      exact le_min (le_max_left _ _) (le_max_left _ _)
    next h =>
      obtain ⟨_,h₁,h₂,h₃⟩ := ok.resolve_left h
      rw [val_min,max_eq_right (Nat.pos_of_ne_zero h : 1 ≤ i)]
      exact min_le_min (stripPrice hc hr hd he h₃ h₁) (stripPrice hc hr hd he h₃ h₂)
  apply max_le_max le_rfl
  rw [← Tax.lossN_val]
  exact sub_le_sub (wholeBase a hs ht hc hr hd he) (le_timesUp _ _)

def Tariff.AxisPaid (p : Tariff) (a : Bounds) (e : Entry) :=
  ∀ r, OpenAt e r → ∀ i, 1 ≤ i → i ≤ 10 → ∀ u, (∀ d, 0 < d → d*r ≤ val p.tax.C → u ≤ p.lower a i r d) →
    p.receipt u r * e.N ≤ e.Q

theorem Tariff.AxisPaid.pay {e : Entry} {w : Span}
    (ha : p.AxisPaid a e) (hs : a.square) (ht : a.tick ≤ 28) (hc : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (hw : val w.start ≤ e.t) (ok : Safe p a w.r i t) :
    val (p.axisPrice w a i t).q*e.N ≤ e.Q := by
  change val (p.pay w.r (p.more a w.r i t))*e.N ≤ e.Q
  rcases Nat.eq_zero_or_pos w.r with he|hr
  · rw [he];simp [Tariff.pay,hq]
  have hi : i ≤ 10 := ok.elim (fun h => by omega) (fun h => h.1)
  have h := ha _ (Span.live hw hr) _ (le_max_left 1 i) (max_le (by decide) hi) _ (fun _ hd he =>
    Tariff.more_bound hs ht hc (val_pos hr) hd he ok)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ hn
  unfold Tariff.pay Tariff.receipt
  rw [if_neg hr.ne',val_min,val_max]
  exact min_le_min (Tariff.limit_bound p w.r)
    (max_le_max (Phase.cartN_le (P:=p.phase) hc hr) le_rfl)

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 28500
variable {a c : Bounds} {p : Tariff} {e : Entry} {x y z : ℕ} {F : ℕ → Bounds}
def Bounds.coarser (a c : Bounds) :=
  a.mode = c.mode ∧ a.G ≤ c.G ∧ a.H ≤ c.H ∧ a.J ≤ c.J ∧ a.g ≤ c.g ∧ a.h ≤ c.h ∧
  a.j ≤ c.j ∧ a.z ≤ c.z ∧ c.tick ≤ a.tick ∧ c.fee ≤ a.fee
instance (a c : Bounds) : Decidable (a.coarser c) := by unfold Bounds.coarser;infer_instance

def Bounds.ready (a : Bounds) :=
  a.square ∧ a.tick ≤ 28 ∧ a.mode ≤ 3
instance (a : Bounds) : Decidable a.ready := by unfold Bounds.ready Bounds.square;infer_instance

def inspect (F : ℕ → Bounds) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,x =>
    let a := F x
    decide a.ready && (decide (a.l = 0) ||
      (decide (a.coarser (F a.l) ∧ a.coarser (F a.r)) &&
      inspect F n a.l && inspect F n a.r))

inductive Path (F : ℕ → Bounds) (x : ℕ) : ℕ → Prop
  | leaf (h : (F x).l=0) : Path F x x
  | left {y : ℕ} (h : (F y).l ≠ 0) (c : Path F x (F y).l) : Path F x y
  | right {y : ℕ} (h : (F y).l ≠ 0) (c : Path F x (F y).r) : Path F x y

theorem Path.split (h : Path F x y) (hy : (F y).l ≠ 0) :
    Path F x (F y).l ∨ Path F x (F y).r := by
  cases h with
  | leaf h => contradiction
  | left _ hc => exact Or.inl hc
  | right _ hc => exact Or.inr hc

theorem Bounds.coarser.trans {b : Bounds} (h : a.coarser b) (g : b.coarser c) :
    a.coarser c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉⟩ := g
  exact ⟨h₀.trans g₀,h₁.trans g₁,h₂.trans g₂,h₃.trans g₃,h₄.trans g₄,h₅.trans g₅,h₆.trans g₆,
    h₇.trans g₇,g₈.trans h₈,g₉.trans h₉⟩

def ValidPath (F : ℕ → Bounds) (x y : ℕ) := Path F x y ∧ ∃ n, inspect F n y = true

theorem ValidPath.leftOrRight (h : ValidPath F x y) (hy : (F y).l ≠ 0) :
    ValidPath F x (F y).l ∨ ValidPath F x (F y).r := by
  obtain ⟨u,n,s⟩ := h
  cases n with
  | zero => simp [inspect] at s
  | succ n =>
    simp only [inspect, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at s
    obtain ⟨⟨_,hl⟩,hr⟩ := s.2.resolve_left hy
    exact (u.split hy).imp (fun t => ⟨t,n,hl⟩) (fun t => ⟨t,n,hr⟩)

theorem inspect.traces {n : ℕ} (h : inspect F n y = true) (u : Path F x y) :
    (F y).ready ∧ (F y).coarser (F x) := by
  induction n generalizing y with
  | zero => simp [inspect] at h
  | succ n ih =>
    simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1,?_⟩
    cases u with
    | leaf => exact ⟨rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
    | left hn hu =>
      obtain ⟨⟨⟨ha,_⟩,hl⟩,_⟩ := h.2.resolve_left hn
      exact ha.trans (ih hl hu).2
    | right hn hu =>
      obtain ⟨⟨⟨_,hb⟩,_⟩,hr⟩ := h.2.resolve_left hn
      exact hb.trans (ih hr hu).2

theorem ValidPath.traces (h : ValidPath F x y) : (F y).ready ∧ (F y).coarser (F x) := by
  obtain ⟨u,n,s⟩ := h
  exact inspect.traces s u

theorem Bounds.coarser.cost (h : a.coarser c) (A r d : ℚ) (hr : 0 ≤ r) :
    axisCost A (val a.z) a.tick r d ≤ axisCost A (val c.z) c.tick r d := by
  obtain ⟨_,_,_,_,_,_,_,hz,ht,_⟩ := h
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right (val_le.mpr hz) hr)
    (max_le_max le_rfl (sub_le_sub le_rfl (Nat.cast_le.mpr ht)))
    (le_max_left _ _) (mul_nonneg (val_nn _) hr))

theorem Bounds.coarser.lower (h : a.coarser c) (r d : ℚ) (i : ℕ) (hr : 0 ≤ r) :
    p.lower a i r d ≤ p.lower c i r d := by
  have hs (j : ℕ) : p.support a j r d ≤ p.support c j r d :=
    max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl)
  exact mul_le_mul_of_nonneg_left (max_le_max (min_le_min (hs _) (hs _))
    (max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl))) (val_nn _)

def Bounds.family (a : Bounds) : Dual.Family :=
  if a.mode=3 then .full else if a.mode=2 then .weak else if a.mode=1 then .front else .base

structure PricedAxis (p : Tariff) (a : Bounds) (e : Entry) : Prop where
  kind : e.family = a.family
  limit : e.N ≤ val a.fee
  degree : val a.G ≤ e.G
  height : val a.H ≤ e.H
  other : val a.J ≤ e.J
  base : val a.g*e.N ≤ e.G
  front : val a.h*e.N ≤ e.H
  reverse : val a.j*e.N ≤ e.J
  paid : a.z ≠ 0 → p.AxisPaid a e

theorem PricedAxis.parent (h : PricedAxis p c e) (hn : 0 ≤ e.N) (hu : a.coarser c) :
    PricedAxis p a e := by
  have hl := hu
  obtain ⟨he,hG,hH,hJ,hg,hh,hj,_,_,hf⟩ := hu
  refine ⟨h.kind.trans (by unfold Bounds.family;rw [he]),h.limit.trans (val_le.mpr hf),
    (val_le.mpr hG).trans h.degree,(val_le.mpr hH).trans h.height,(val_le.mpr hJ).trans h.other,
    (mul_le_mul_of_nonneg_right (val_le.mpr hg) hn).trans h.base,
    (mul_le_mul_of_nonneg_right (val_le.mpr hh) hn).trans h.front,
    (mul_le_mul_of_nonneg_right (val_le.mpr hj) hn).trans h.reverse,?_⟩
  intro hz r hr i h₀ hi u hq
  have hz' : c.z ≠ 0 := by
    have he := hl.2.2.2.2.2.2.2.1
    omega
  exact h.paid hz' r hr i h₀ hi u fun d hd hx => (hq d hd hx).trans (hl.lower r d i hr.2.1.le)

end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 3400000
set_option maxRecDepth 31000
def firstTag (k : ℕ) := if k=4 then 0 else if k=5 then 9 else if k=6 then 422 else 605
structure Licensed (F : ℕ → Bounds) : Prop where
  a : inspect F 16 0 = true
  b : inspect F 16 9 = true
  c : inspect F 16 422 = true
  d : inspect F 16 605 = true

theorem Licensed.atStart {F : ℕ → Bounds} (u : Licensed F) (k : ℕ) :
    inspect F 16 (firstTag k) = true := by
  unfold firstTag
  split
  · exact u.a
  split
  · exact u.b
  split
  · exact u.c
  exact u.d
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {a : Bounds} {p : Tariff} {e : Entry} {b : QuotePanel} {w : Span} {k i x v y : ℕ}

theorem PricedAxis.possible (u : PricedAxis p a e) (hw : w.range.Inside e) :
    a.possible w = true := by
  have h := u.kind
  unfold Bounds.family at h
  have G := hw.G
  have H := hw.H
  have J := hw.J
  have g := hw.g
  have f := hw.h
  have back := val_le.mp (u.other.trans hw.back)
  unfold Bounds.possible
  split
  next h₃ =>
    rw [if_pos h₃] at h
    simp only [Entry.sG,Entry.sH,Entry.sJ,h,Family.strongG,Family.strongH,Family.strongJ,if_true] at G H J
    exact decide_eq_true ⟨val_le.mp (u.degree.trans G),val_le.mp (u.height.trans H),val_le.mp (u.other.trans J)⟩
  next h₃ =>
    rw [if_neg h₃] at h
    split
    next h₂ =>
      rw [if_pos h₂] at h
      simp only [Entry.g,Entry.h,h,Family.useG,Family.useH,if_true] at g f
      exact decide_eq_true ⟨val_le.mp (u.degree.trans g),val_le.mp (u.height.trans f),back⟩
    next h₂ =>
      rw [if_neg h₂] at h
      split
      next h₁ =>
        rw [if_pos h₁] at h
        simp only [Entry.sH,h,Family.strongH,if_true] at H
        exact decide_eq_true ⟨val_le.mp (u.height.trans H),back⟩
      exact decide_eq_true ⟨val_le.mp (u.height.trans hw.front),back⟩

theorem PricedAxis.jet (u : PricedAxis p a e) (hs : a.ready)
    (hw : w.range.Inside e) (ha : 2 ≤ a.mode) :
    e.g = e.G ∧ e.G ≤ val (if a.mode=2 then w.g else w.G) := by
  have hi := hs.2.2
  by_cases he : a.mode=2
  · have h := u.kind.trans (show a.family=.weak by unfold Bounds.family;rw [he];rfl)
    have hg : e.g=e.G := by simp [Entry.g,h,Family.useG]
    rw [if_pos he]
    exact ⟨hg,hg.ge.trans hw.g⟩
  have h := u.kind.trans (show a.family=.full by
    unfold Bounds.family;rw [show a.mode=3 by omega];rfl)
  have hg : e.sG=e.G := by simp [Entry.sG,h,Family.strongG]
  rw [if_neg he]
  exact ⟨by simp [Entry.g,h,Family.useG],hg.ge.trans hw.G⟩

theorem PricedAxis.frontCap (u : PricedAxis p a e) (hs : a.ready)
    (hw : w.range.Inside e) (ha : a.mode ≠ 0) :
    e.h = e.H ∧ e.H ≤ val (if a.mode=2 then w.h else w.H) := by
  have hi := hs.2.2
  by_cases he : a.mode=2
  · have h := u.kind.trans (show a.family=.weak by unfold Bounds.family;rw [he];rfl)
    have hg : e.h=e.H := by simp [Entry.h,h,Family.useH]
    rw [if_pos he]
    exact ⟨hg,hg.ge.trans hw.h⟩
  have h : e.family=.front ∨ e.family=.full := by
    rcases show a.mode=1 ∨ a.mode=3 by omega with hh|hh
    · exact Or.inl (u.kind.trans (by unfold Bounds.family;rw [hh];rfl))
    exact Or.inr (u.kind.trans (by unfold Bounds.family;rw [hh];rfl))
  have hh : e.h=e.H ∧ e.sH=e.H := by
    rcases h with h|h <;> simp [Entry.h,Entry.sH,h,Family.strongH,Family.useH]
  rw [if_neg he]
  exact ⟨hh.1,hh.2.ge.trans hw.H⟩

def QuotePanel.indexed (b : QuotePanel) :=
  b.scripts.all (fun s => decide (3 < s.kind → s.kind < 9 → s.first = firstTag s.kind))

theorem Observed.axes (h : Observed b e) (ha : b.well = true)
    (hs : Licensed b.sheet.book) (hd : b.indexed = true)
    (hk : 4 ≤ k) (hu : k ≤ 7) (route : Path b.sheet.book x (firstTag k))
    (u : PricedAxis b.sheet.law (b.sheet.book x) e) : b.Assessed e := by
  have mem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hm,rfl⟩ := QuotePanel.script ha mem
  have hf : s.first = firstTag s.kind := (of_decide_eq_true
    (List.all_eq_true.mp hd s hm)) hk (by omega)
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup ha
  let P := ValidPath b.sheet.book x
  have beginPath : P s.first := by rw [hf];exact ⟨route,16,hs.atStart _⟩
  have hb (i : ℕ) (hi : P i) : (b.sheet.book i).ready ∧ PricedAxis b.sheet.law (b.sheet.book i) e :=
    ⟨hi.traces.1,u.parent h.count hi.traces.2⟩
  refine Or.inr ⟨s,hm,P,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,beginPath,fun l => by omega,fun l => by omega⟩
  · exact fun i _ _ hi => hi.leftOrRight
  · intro t _ ht;omega
  · exact fun t v _ _ => (hb _ v.path).2.possible (h.window v)
  · exact fun _ v => h.component v
  intro t v y hv hl
  have h₁ : ¬ s.kind ≤ 3 := by omega
  have h₂ : s.kind < 9 := by omega
  simp only [Evaluated,if_neg h₁,if_pos h₂]
  simp only [Sheet.legal,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
  have ok : Safe b.sheet.law (b.sheet.book t.tag) (b.sheet.window t).r (v%16) (v/16) :=
    hl.imp (fun c => c.1) (fun c => c.2)
  obtain ⟨hr,he⟩ := hb _ hv.path
  refine ⟨?_,he.limit,he.degree,
    he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.window hv),he.frontCap hr (h.window hv)⟩
  by_cases hz : (b.sheet.book t.tag).z = 0
  · simp only [Tariff.axisPrice,if_pos hz]
    exact h.plain.local (w:=b.sheet.window t) hc h.count h.debit hv.before (fun _ => val_zero.le)
  exact (he.paid hz).pay hr.1 hr.2.1 hc h.count h.debit hv.before ok

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
variable {b : QuotePanel} {e : Entry}

inductive Item (b : QuotePanel) (e : Entry) : Prop where
  | free (ht : e.t = val b.stop)
  | small (hs : Small b.sheet.law.phase e)
  | curve {k : ℕ} (hp : Profile b.sheet.law e k)
  | axis {k x : ℕ} (hk : 4 ≤ k) (hu : k ≤ 7)
      (route : Path b.sheet.book x (firstTag k))
      (bound : PricedAxis b.sheet.law (b.sheet.book x) e)

theorem Item.assessed (u : Item b e) (o : Observed b e) (a : b.well = true)
    (l : Licensed b.sheet.book) (i : b.indexed = true) : b.Assessed e := by
  cases u with
  | free t => exact o.last a t
  | small h => exact o.small a h
  | curve h => exact o.profile a h
  | axis hk hu route bound => exact o.axes a l i hk hu route bound
end Iris71.Certificate.Corridor.Auction
end
end UnitFarePoint7112

section UnitRevisedSpot
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

structure Witness (b : QuotePanel) (r : Entry) : Prop where
  plain : b.sheet.law.Paid r (fun _ => 0)
  early : r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val z.H ∧ r.sJ ≤ val z.H ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

theorem Witness.apply (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hs : val 215000 ≤ r.t) (ht : r.t ≤ val b.stop)
    (hn : 0 ≤ r.N) (hc : r.N ≤ 251) (hq : 0 ≤ r.Q) (hm : r.Q ≤ rat 200 b.sheet.law.hi)
    (hg : 0 ≤ r.G) (h₁ : r.G/2 ≤ r.H) (h₂ : r.G/2 ≤ r.J)
    (w : 0 < r.N → Witness b r) : b.Assessed r := by
  have hH : 0 ≤ r.H := ((div_nonneg hg (by norm_num : (0:ℚ) ≤ 2))).trans h₁
  have hJ : 0 ≤ r.J := (div_nonneg hg (by norm_num)).trans h₂
  have free : val b.free.q*r.N ≤ r.Q → b.Assessed r := by
    intro h
    have hg' : 0 ≤ r.g := by unfold Entry.g;split <;> first | exact hg | exact le_rfl
    have hh' : 0 ≤ r.h := by unfold Entry.h;split <;> first | exact hH | exact le_rfl
    exact Or.inl ⟨hn,hc,ht,h,hg',hh',hH,hJ⟩
  rcases hn.eq_or_lt with u|u
  · exact free (by rw [← u,mul_zero];exact hq)
  rcases le_or_gt (val b.free.q*r.N) r.Q with z|z
  · exact free z
  have a := w u
  rcases ht.eq_or_lt with h|h
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc'⟩ := QuotePanel.setup ok
    have hv := a.plain.local (w:=z) (q:=0) hc' hn hq h.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    apply free
    simp only [QuotePanel.free]
    exact hv
  obtain ⟨h₀,hp,hr⟩ := a.early z h
  exact hp.assessed ⟨hs,ht,hn,hc,hq,hm,h₀,hg,hH,hJ,h₁,h₂,a.plain,hr⟩ ok hl ha

theorem second_half (A : Ideal R) (axis : Bool) (he : 0 < E) (hp : Parent A axis) :
    (multiplier axis E * degreeG A) / 2 ≤ secondProjection.actual E axis A := by
  change multiplier axis E * degreeG A / 2 ≤
    multiplier axis E * (degreeG A / 2 + secondProjection.I A / (4*secondProjection.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
  have hi : 0 ≤ secondProjection.I A := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) secondProjection.β_pos).le)

theorem Regular.spot (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 250220000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hp : P ∈ sponsors N C i Δ cut)
    (hw : 0 < (postedRow N C i D Δ cut P).N → Witness b (postedRow N C i D Δ cut P)) :
    b.Assessed (postedRow N C i D Δ cut P) := by
  let pick := choose N C i D Δ cut
  let row := postedRow N C i D Δ cut
  have he := s.survey.scale.large
  have reg := q.register E pick s.located.gap
  have hq (A : Ideal R) (_ : A ∈ sponsors N C i Δ cut) : 0 ≤ (row A).Q := by
    apply sum_nonneg
    intro a ha
    have ha' : a ∈ q.children.nodes := (mem_filter.mp ha).1
    exact firstProjection.pay_nn he (rat_nonneg _ _) (q.children.nonneg a ha') (q.children.valid a ha')
  have degree : 0 ≤ (row P).G ∧ (row P).G/2 ≤ (row P).H ∧ (row P).G/2 ≤ (row P).J := by
    by_cases h : P = ⊥
    · simp [row,postedRow,registerRow,h]
    have u := reg.parent P hp h
    simp only [row,postedRow,registerRow,ite_eq_right h]
    exact ⟨mul_nonneg (mult_pos he _).le (degreeG_nn u),first_half P _ he u,second_half P _ he u⟩
  refine Witness.apply ok hl ha (reg.time P hp) ?_ (reg.samples P hp) ?_ (hq P hp) ?_
    degree.1 degree.2.1 degree.2.2 hw
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 250220000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedSpot

section UnitRevisedKids
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

/-- At a late time all samples are already attached to a child of dimension
    one or two, and a sample can be attached to only one child. -/
theorem Regular.late_sum (q : Regular N C i j g w Γ Δ cut) (P : Ideal R)
    (ht : value 900000 < closeTime i N C P) :
    ((fiber Δ (home N C i cut) P).card : ℚ) ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, ((fiber Δ cut A).card : ℚ) := by
  let B := fiber Δ (home N C i cut) P
  let U := mine (kids Δ cut) (seating N C i) P
  have cov : ∀ z ∈ B, cut z ∈ U := by
    intro z hz
    obtain ⟨hv,he⟩ := fiber_mem.mp hz
    change seating N C i (cut z) = P at he
    have hu := (q.ok z hv).2.1
    have hd : dim (cut z) ≤ 2 := by
      by_contra! bad
      have h₀ := (seated N C i (cut z)).high3 (q.has z (q.sub hv)) (by omega)
      rw [he] at h₀
      exact ht.not_ge h₀
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut hv,hd⟩,he⟩
  have hsum := fiber_sum B cut cov
  apply hsum.ge.trans
  apply sum_le_sum
  intro A _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hv,he⟩ := fiber_mem.mp hz
  exact fiber_mem.mpr ⟨(fiber_mem.mp hv).1,he⟩

def adjustedChild (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin)
    (Δ : Finset K) (cut : K → Ideal R) (A : Ideal R) :=
  max 0 ((((fiber Δ cut A).card : ℚ) - adjustment N C i A)/scale)

theorem Regular.family_size (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (ht : value 900000 < closeTime i N C P) :
    (postedRow N C i D Δ cut P).N ≤
      ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustedChild N C i Δ cut A := by
  have hp' : 0 ≤ reserveAt E P := by
    by_cases hn : P = ⊥
    · simp [reserveAt,posted,hn]
    have h₀ := (q.sponsor hp hn).1
    have h₁ := firstProjection.actual_nn s.survey.scale.large h₀
    have h₂ := secondProjection.actual_nn s.survey.scale.large h₀
    simp only [reserveAt,posted,ite_eq_right hn]
    exact add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)
  let U := mine (kids Δ cut) (seating N C i) P
  have h : (∑ A ∈ U, ((((fiber Δ cut A).card : ℚ)-adjustment N C i A)/scale)) ≤
      ∑ A ∈ U, adjustedChild N C i Δ cut A := sum_le_sum fun _ _ => le_max_right ..
  rw [← Finset.sum_div,sum_sub_distrib] at h
  apply max_le (sum_nonneg fun _ _ => le_max_left ..)
  apply le_trans _ h
  exact div_le_div_of_nonneg_right
    (sub_le_sub (q.late_sum P ht) ((le_add_of_nonneg_left hp').trans (le_max_right ..))) Frame.scale_pos.le

def ChildRates (p : Tariff) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ)
    (Δ : Finset K) (cut : K → Ideal R) :=
  ∀ A ∈ kids Δ cut, ∀ r : ℚ, 0 < r → r ≤ closeTime i N C (seating N C i A) - value 215000 →
    p.receipt 0 r * adjustedChild N C i Δ cut A ≤ nodeDebit N C i E A

theorem Regular.base_charge (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (P : Ideal R) (hp : P ∈ sponsors N C i Δ cut)
    (p : Tariff) (fees : ChildRates p N C i E Δ cut) :
    p.Paid (postedRow N C i D Δ cut P) (fun _ => 0) := by
  intro r h
  have hi := q.family_size (D:=D) s P hp h.1
  by_cases hz : 0 ≤ p.receipt 0 r
  · apply le_trans (mul_le_mul_of_nonneg_left hi hz)
    rw [mul_sum]
    change _ ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
    apply sum_le_sum
    intro A ha
    obtain ⟨hA,he⟩ := mem_filter.mp ha
    apply fees A hA r h.2.1
    rw [he]
    exact h.2.2
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (le_max_left ..))
  change 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  apply sum_nonneg
  intro A ha
  have hA := (mem_filter.mp ha).1
  exact firstProjection.pay_nn s.survey.scale.large (Dual.val_nn _) (q.children.nonneg A hA)
    (q.kid hA).2.2.2

end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedKids

section UnitRevisedLineFees
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def field : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def V : ℚ := 92151602049024/682029720077824
def gap : ℚ := 17/10000
def v : ℚ := 2507/100000
def c : ℚ := 89/10*v
def rev (p : Tariff) (E : ℚ) := rat 200 p.hi * 4*A*V*E^2/(gap*field)
def forward (E : ℚ) := gap*scale/(4*B*V*field*E^2)
def rect (a : ℚ) := 10288*11/1000000*a
def off (a : ℚ) := c*(v+1/1000)*a
def unitFee (a u : ℚ) := max (rect a/u) (c+off a/u)
def tax (u n n' H : ℚ) := 35*n' + n + 710000000*gap*u*H
def bill (a u n n' H : ℚ) := unitFee a u*field*n + tax u n n' H

def Ready (p : Tariff) (E : ℚ) : Prop :=
  0 < E ∧ 0 < p.rect ∧ 0 < p.goal ∧
  rect (rev p E) * 100000000 ≤ p.rect ∧ c * 100000 ≤ p.slope ∧
  off (rev p E) * 100000000 ≤ p.rel ∧ p.goal ≤ 1000000*forward E ∧ rev p E ≤ 1 ∧
  rat 200 p.hi * (4*B*V*E^2) ≤ 8/1000 * field * gap
instance (p : Tariff) (E : ℚ) : Decidable (Ready p E) := by unfold Ready; infer_instance

theorem field_pos : 0 < field := by norm_num [field]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem test : Rect.Test 11 3 v := by constructor <;> norm_num [v]
theorem c_pos : 0 < c := by norm_num [c,v]
theorem nonneg (p : Tariff) (E : ℚ) : 0 ≤ rev p E := by
  unfold rev rat A V gap field
  positivity
theorem baseFee (a u : ℚ) (ha : 0 ≤ a) (hu : 0 < u) : c ≤ unitFee a u :=
  le_trans (le_add_of_nonneg_right (div_nonneg
    (show 0 ≤ off a by unfold off c v; positivity) hu.le)) (le_max_right ..)

variable {p : Tariff} {E a u n n' H N r y : ℚ}
theorem fee_step (ha : 0 ≤ a) (hy : 0 < y) (hu : y ≤ u) : unitFee a u ≤ unitFee a y := by
  apply max_le_max
  · exact div_le_div_of_nonneg_left (by unfold rect;positivity) hy hu
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold off c v;positivity) hy hu)

theorem limitAt (h : Ready p E) (hy : 0 < y) :
    y^2*p.goal / max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100) * unitFee (rev p E) y
      ≤ y * forward E := by
  obtain ⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩ := h
  have hp' : 0 < (p.rect:ℚ) := by exact_mod_cast hp
  let d := max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)
  have hd : 0 < d := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hx : 1000000*y*unitFee (rev p E) y ≤ d := by
    unfold unitFee
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 1000000*y)]
    apply max_le_max
    · field_simp
      linarith only [h₁]
    rw [mul_add,show (1000000*y)*(off (rev p E)/y) = 1000000*off (rev p E) by field_simp]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hb := c_pos.trans_le (baseFee _ _ (nonneg p E) hy)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]

theorem payLine (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n) :
    p.limit r * (unitFee (rev p E) u*field*n/scale) ≤ u*gap*n/(4*B*V*E^2) := by
  have hy : 0 < r+gap := by unfold gap;positivity
  have he := h.1
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    have hm : 0 ≤ max (p.rect/100:ℚ) (10*p.slope*(r+gap)+p.rel/100) :=
      le_trans (by positivity) (le_max_left _ _)
    exact div_nonneg (by positivity) hm
  have hs : p.limit r * unitFee (rev p E) u ≤ u*forward E := by
    apply le_trans (mul_le_mul_of_nonneg_left (fee_step (nonneg p E) hy hu) hz)
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    exact (limitAt h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
  have hb : 0 < 4*B*V*E^2 := by unfold B V;positivity
  calc
    _ = p.limit r * unitFee (rev p E) u * (field*n/scale) := by ring
    _ ≤ u*forward E * (field*n/scale) := mul_le_mul_of_nonneg_right hs
      (div_nonneg (mul_nonneg field_pos.le hn) scale_pos.le)
    _ = _ := by
      unfold forward
      have := field_pos
      have := scale_pos
      have hB : 0 < B := by norm_num [B]
      have hV : 0 < V := by norm_num [V]
      field_simp
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
set_option maxHeartbeats 3200000
set_option maxRecDepth 31000
structure Caps (a u n n' H : ℚ) : Prop where
  pos : 0 ≤ a
  low : a ≤ 1
  time : 171/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ a*field

variable {a u n n' H N m j δ : ℚ}

theorem Caps.live (h : Caps a u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.loss (h : Caps a u n n' H) : 8900*H ≤ 710000000*gap*u*H := by
  apply mul_le_mul_of_nonneg_right _ h.height
  unfold gap
  linarith only [h.time]
theorem Caps.main (h : Caps a u n n' H) : 0 ≤ unitFee a u*field*n :=
  mul_nonneg (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le) h.degree.le
theorem Caps.value (h : Caps a u n n' H) : 8900*H ≤ bill a u n n' H := by
  unfold bill tax
  linarith only [h.main,h.loss,h.reverse,h.degree]
theorem Caps.seed (h : Caps a u n n' H) : field*3*n/1000+n' ≤ bill a u n n' H := by
  have hf : 3/1000 ≤ unitFee a u := le_trans (by norm_num [c,v]) (baseFee _ _ h.pos h.live)
  have hg := mul_le_mul_of_nonneg_right hf (mul_nonneg field_pos.le h.degree.le)
  unfold bill tax
  linarith only [hg,h.reverse,h.degree,h.loss,h.height]

theorem Caps.small (h : Caps a u n n' H) (he : field*n ≤ n') : n ≤ 1000 := by
  have hr := (mul_le_mul_of_nonneg_left he h.live.le).trans
    (h.cap.trans (mul_le_mul_of_nonneg_right h.low field_pos.le))
  have hx := mul_le_mul_of_nonneg_right h.time (mul_nonneg field_pos.le h.degree.le)
  unfold field at hr hx
  linarith only [hr,hx]

theorem Caps.rectangle (h : Caps a u n n' H) :
    8900/1000*(11*n*n'/1000+1000*H) ≤ bill a u n n' H := by
  have h₀ : 8900/1000*11*n'/1000 ≤ unitFee a u * field := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
    rw [div_mul_eq_mul_div _ u field]
    apply (le_div_iff₀ h.live).mpr
    unfold rect
    linarith only [h.cap,mul_nonneg h.pos field_pos.le]
  unfold bill tax
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1000 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    j*δ ≤ (v+1/1000)*v*n*n' + v*(1000/11)*n' + (5/2)*v*(1000/11)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ m := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : m*j+m ≤ (v+1/1000)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1000/11 := by linarith only [hn.vertical]
  have h₄ : m*j+m+j ≤ (5/2)*v*n := by
    have hx := hn.horizontal
    have hu := hn.area
    unfold v at hu ⊢
    linarith only [hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
  have h₅ := mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
    (mul_nonneg (by positivity) h.degree.le)
  have h₆ := mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
  have h₇ := mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
    (mul_nonneg (by positivity) h.degree.le)
  apply le_of_mul_le_mul_right _ h.degree
  linarith only [mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
    mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]

theorem Caps.relation (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1000 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    89/10*j*(field*m+δ)+j ≤ bill a u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area field_pos.le
  have h₂ : off a/u*field ≥ c*(v+1/1000)*n' := by
    rw [ge_iff_le,div_mul_eq_mul_div]
    apply (le_div_iff₀ h.live).mpr
    have hx : 0 ≤ c*(v+1/1000) := by norm_num [c,v]
    unfold off
    linarith only [mul_le_mul_of_nonneg_left h.cap hx]
  have h₃ : j ≤ n := by
    have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ j by linarith only [hj])
    have h₅ := mul_le_mul_of_nonneg_right test.small.le h.degree.le
    linarith only [h₄,h₅,hn.area,h.degree]
  have h₄ := mul_le_mul_of_nonneg_right
    (show c + off a/u ≤ unitFee a u from le_max_right ..) (mul_nonneg field_pos.le h.degree.le)
  have h₅ := mul_le_mul_of_nonneg_right h₂ h.degree.le
  unfold c at h₄ h₅
  unfold v at h₀ h₁ h₄ h₅
  unfold bill tax
  linarith only [h₀,h₁,h₃,h₄,h₅,h.loss,h.height,h.reverse]

theorem Caps.lift (h : Caps a u n n' H) {n₁ : ℚ} (hp : 0 < n₁) (hle : n₁ ≤ n) :
    Caps a u n₁ n' H ∧ bill a u n₁ n' H ≤ bill a u n n' H := by
  refine ⟨{h with degree:=hp},?_⟩
  have ht := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le)
  unfold bill tax
  linarith only [ht,hle]
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual (val)
variable {p : Tariff} {E u n n' H N r : ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

theorem Ready.financed (h : Ready p E) (hu : 171/20000 ≤ u)
    (hn : 0 < n) (hr : 0 ≤ n') (hh : 0 ≤ H)
    (hq : u*gap*(n/(4*B*V*E^2)) ≤ rat 200 p.hi)
    (hq' : u*gap*(n'/(4*A*V*E^2)) ≤ rat 200 p.hi) :
    n < field ∧ Caps (rev p E) u n n' H := by
  obtain ⟨he,_,_,_,_,_,_,ha,hf⟩ := h
  have bg : 0 < 4*B*V*E^2 := by unfold B V; positivity
  have ag : 0 < 4*A*V*E^2 := by unfold A V; positivity
  rw [← mul_div_assoc,div_le_iff₀ bg] at hq
  rw [← mul_div_assoc,div_le_iff₀ ag] at hq'
  refine ⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
  · have hl := hq.trans hf
    unfold gap at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hu hn.le,field_pos]
  have hg : 0 < gap := by norm_num [gap]
  unfold rev
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg field_pos)]
  linarith only [mul_le_mul_of_nonneg_right hq' field_pos.le]

theorem Ready.adjust (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n)
    (hb : N ≤ bill (rev p E) u n n' H) :
    p.limit r * ((N-tax u n n' H)/scale) ≤ u*gap*(n/(4*B*V*E^2)) := by
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  rw [← mul_div_assoc (u*gap) n]
  apply le_trans _ (payLine h hr hu hn)
  apply mul_le_mul_of_nonneg_left _ hz
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) scale_pos.le
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
set_option maxHeartbeats 2500000
namespace Iris71.Certificate.Corridor.Auction.Lines
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1000 → N ≤ 8900*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1000 → N ≤ 8900*H
  span : let A := breadth 11 (finrank k E) 1000
    support k α β A 1000 = ⊤ → N ≤ 8900/1000*(A*n'+1000*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ field*horizontal F+n' ∨ n' = field*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 11 v 1000 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u a : ℚ}
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps a u (finrank k E) n' H) : N ≤ bill a u (finrank k E) n' H := by
  rcases test.alternative (by decide : (0:ℕ) < 1000) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply le_trans _ hc.rectangle
    have hh := h.span h₀
    have hl : (breadth 11 (finrank k E) 1000 : ℚ) ≤ 11*finrank k E/1000 := by
      unfold breadth
      push_cast
      exact Nat.floor_le (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hl hc.reverse]
  rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
  · rcases h.seed F hp hf hz with he|he
    · apply le_trans _ hc.seed
      push_cast at ha
      linarith only [he,mul_le_mul_of_nonneg_left ha field_pos.le]
    · apply le_trans _ hc.value
      exact h.small (by exact_mod_cast hc.small he.ge)
  rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
  · apply le_trans _ hc.value
    apply h.value F hp hf hz hj
    have hh : (F.natDegree : ℚ) ≤ 1000 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end Iris71.Certificate.Corridor.Auction.Lines
end
namespace Iris71.Certificate.Corridor.Auction
def Fitted (p : QuotePanel) (i : Bin) (b : Scheme) (E : ℚ) : Prop :=
  p.sheet.law.hi = i.hi ∧ p.sheet.rate = b ∧ p.stop = i.stop ∧ p.well = true ∧
  Licensed p.sheet.book ∧ p.indexed = true ∧ Lines.Ready p.sheet.law E ∧ Verified p

end Iris71.Certificate.Corridor.Auction
end UnitRevisedLineFees

section UnitFareBook0
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited0 : Licensed forest0 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end UnitFareBook0

section UnitFareBook1
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited1 : Licensed forest1 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end UnitFareBook1

section UnitFareBook2
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited2 : Licensed forest2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end UnitFareBook2

section UnitFareBook3
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited3 : Licensed forest3 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end UnitFareBook3

section UnitFareBook4
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited4 : Licensed forest4 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
end UnitFareBook4

section UnitFare7112
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 45000000
set_option maxRecDepth 45000

def Surveyed (p : QuotePanel) := p.well = true ∧ Licensed p.sheet.book ∧ p.indexed = true

theorem consSurvey {k : ℕ} {l : List Bin} {i : Bin}
    (h : Surveyed (venue k i)) (ht : ∀ j ∈ l, Surveyed (venue k j)) :
    ∀ j ∈ i::l, Surveyed (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h'
  · exact h
  exact ht j h'
theorem atPanel0 : Surveyed panel0 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel1 : Surveyed panel1 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel2 : Surveyed panel2 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel3 : Surveyed panel3 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel4 : Surveyed panel4 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel5 : Surveyed panel5 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel6 : Surveyed panel6 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel7 : Surveyed panel7 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel8 : Surveyed panel8 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel9 : Surveyed panel9 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel10 : Surveyed panel10 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel11 : Surveyed panel11 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel12 : Surveyed panel12 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel13 : Surveyed panel13 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel14 : Surveyed panel14 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel15 : Surveyed panel15 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel16 : Surveyed panel16 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel17 : Surveyed panel17 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel18 : Surveyed panel18 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel19 : Surveyed panel19 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel20 : Surveyed panel20 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel21 : Surveyed panel21 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel22 : Surveyed panel22 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel23 : Surveyed panel23 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel24 : Surveyed panel24 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel26 : Surveyed panel26 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel27 : Surveyed panel27 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel28 : Surveyed panel28 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel29 : Surveyed panel29 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel30 : Surveyed panel30 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel31 : Surveyed panel31 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel32 : Surveyed panel32 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel33 : Surveyed panel33 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel34 : Surveyed panel34 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel35 : Surveyed panel35 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel36 : Surveyed panel36 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel37 : Surveyed panel37 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel38 : Surveyed panel38 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel39 : Surveyed panel39 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel40 : Surveyed panel40 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel41 : Surveyed panel41 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel42 : Surveyed panel42 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel43 : Surveyed panel43 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel44 : Surveyed panel44 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel45 : Surveyed panel45 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel46 : Surveyed panel46 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel47 : Surveyed panel47 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel48 : Surveyed panel48 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel49 : Surveyed panel49 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel50 : Surveyed panel50 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel52 : Surveyed panel52 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel53 : Surveyed panel53 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel54 : Surveyed panel54 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel55 : Surveyed panel55 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel56 : Surveyed panel56 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel57 : Surveyed panel57 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel58 : Surveyed panel58 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel59 : Surveyed panel59 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel60 : Surveyed panel60 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel61 : Surveyed panel61 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel62 : Surveyed panel62 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel63 : Surveyed panel63 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel64 : Surveyed panel64 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel65 : Surveyed panel65 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel66 : Surveyed panel66 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel67 : Surveyed panel67 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel68 : Surveyed panel68 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel69 : Surveyed panel69 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel70 : Surveyed panel70 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel71 : Surveyed panel71 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel72 : Surveyed panel72 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel73 : Surveyed panel73 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel74 : Surveyed panel74 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel75 : Surveyed panel75 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel76 : Surveyed panel76 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel78 : Surveyed panel78 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel79 : Surveyed panel79 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel80 : Surveyed panel80 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel81 : Surveyed panel81 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel82 : Surveyed panel82 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel83 : Surveyed panel83 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel84 : Surveyed panel84 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel85 : Surveyed panel85 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel86 : Surveyed panel86 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel87 : Surveyed panel87 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel88 : Surveyed panel88 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel89 : Surveyed panel89 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel90 : Surveyed panel90 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel91 : Surveyed panel91 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel92 : Surveyed panel92 := ⟨by decide +kernel,audited0,by decide +kernel⟩
theorem atPanel93 : Surveyed panel93 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel94 : Surveyed panel94 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel95 : Surveyed panel95 := ⟨by decide +kernel,audited1,by decide +kernel⟩
theorem atPanel96 : Surveyed panel96 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel97 : Surveyed panel97 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel98 : Surveyed panel98 := ⟨by decide +kernel,audited2,by decide +kernel⟩
theorem atPanel99 : Surveyed panel99 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel100 : Surveyed panel100 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel101 : Surveyed panel101 := ⟨by decide +kernel,audited3,by decide +kernel⟩
theorem atPanel102 : Surveyed panel102 := ⟨by decide +kernel,audited4,by decide +kernel⟩
theorem survey0 : ∀ i ∈ Settlement.lane 0, Surveyed (venue 0 i) :=
  consSurvey atPanel0 <|
  consSurvey atPanel26 <|
  consSurvey atPanel52 <|
  consSurvey atPanel78 <|
  consSurvey atPanel1 <|
  consSurvey atPanel27 <|
  consSurvey atPanel53 <|
  consSurvey atPanel79 <|
  consSurvey atPanel2 <|
  consSurvey atPanel28 <|
  consSurvey atPanel54 <|
  consSurvey atPanel80 <|
  consSurvey atPanel3 <|
  consSurvey atPanel29 <|
  consSurvey atPanel55 <|
  consSurvey atPanel81 <|
  consSurvey atPanel4 <|
  consSurvey atPanel30 <|
  consSurvey atPanel56 <|
  consSurvey atPanel82 <|
  consSurvey atPanel5 <|
  consSurvey atPanel31 <|
  consSurvey atPanel57 <|
  consSurvey atPanel83 <|
  consSurvey atPanel6 <|
  consSurvey atPanel32 <|
  consSurvey atPanel58 <|
  consSurvey atPanel84 <|
  consSurvey atPanel7 <|
  consSurvey atPanel33 <|
  consSurvey atPanel59 <|
  consSurvey atPanel85 <|
  consSurvey atPanel8 <|
  consSurvey atPanel34 <|
  consSurvey atPanel60 <|
  consSurvey atPanel86 <|
  consSurvey atPanel9 <|
  consSurvey atPanel35 <|
  consSurvey atPanel61 <|
  consSurvey atPanel87 <|
  consSurvey atPanel10 <|
  consSurvey atPanel36 <|
  consSurvey atPanel62 <|
  consSurvey atPanel88 <|
  consSurvey atPanel11 <|
  consSurvey atPanel37 <|
  consSurvey atPanel63 <|
  consSurvey atPanel89 <|
  consSurvey atPanel12 <|
  consSurvey atPanel38 <|
  consSurvey atPanel64 <|
  consSurvey atPanel90 <|
  consSurvey atPanel13 <|
  consSurvey atPanel39 <|
  consSurvey atPanel65 <|
  consSurvey atPanel91 <|
  consSurvey atPanel14 <|
  consSurvey atPanel40 <|
  consSurvey atPanel66 <|
  consSurvey atPanel92 <|
  consSurvey atPanel15 <|
  consSurvey atPanel41 <|
  (by simp)
theorem survey1 : ∀ i ∈ Settlement.lane 1, Surveyed (venue 1 i) :=
  consSurvey atPanel67 <|
  consSurvey atPanel93 <|
  consSurvey atPanel16 <|
  consSurvey atPanel42 <|
  consSurvey atPanel68 <|
  consSurvey atPanel94 <|
  consSurvey atPanel17 <|
  consSurvey atPanel43 <|
  consSurvey atPanel69 <|
  consSurvey atPanel95 <|
  consSurvey atPanel18 <|
  consSurvey atPanel44 <|
  consSurvey atPanel70 <|
  (by simp)
theorem survey2 : ∀ i ∈ Settlement.lane 2, Surveyed (venue 2 i) :=
  consSurvey atPanel96 <|
  consSurvey atPanel19 <|
  consSurvey atPanel45 <|
  consSurvey atPanel71 <|
  consSurvey atPanel97 <|
  consSurvey atPanel20 <|
  consSurvey atPanel46 <|
  consSurvey atPanel72 <|
  consSurvey atPanel98 <|
  consSurvey atPanel21 <|
  consSurvey atPanel47 <|
  (by simp)
theorem survey3 : ∀ i ∈ Settlement.lane 3, Surveyed (venue 3 i) :=
  consSurvey atPanel73 <|
  consSurvey atPanel99 <|
  consSurvey atPanel22 <|
  consSurvey atPanel48 <|
  consSurvey atPanel74 <|
  consSurvey atPanel100 <|
  consSurvey atPanel23 <|
  consSurvey atPanel49 <|
  consSurvey atPanel75 <|
  consSurvey atPanel101 <|
  consSurvey atPanel24 <|
  consSurvey atPanel50 <|
  consSurvey atPanel76 <|
  (by simp)
theorem survey4 : ∀ i ∈ Settlement.lane 4, Surveyed (venue 4 i) :=
  consSurvey atPanel102 <|
  (by simp [lane4])

theorem Item.atVenue {i : Bin} {k : ℕ} {e : Dual.Entry}
    (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) (o : Observed (venue k i) e)
    (a : Item (venue k i) e) : (venue k i).Assessed e := by
  have h : Surveyed (venue k i) := by
    interval_cases k
    · exact survey0 i hi
    · exact survey1 i hi
    · exact survey2 i hi
    · exact survey3 i hi
    exact survey4 i hi
  exact a.assessed o h.1 h.2.1 h.2.2
end Iris71.Certificate.Corridor.Auction
end UnitFare7112
