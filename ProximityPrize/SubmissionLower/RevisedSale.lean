import ProximityPrize.SubmissionLower.PriceRules7112
set_option Elab.async false
set_option linter.all false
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
