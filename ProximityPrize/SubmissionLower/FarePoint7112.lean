-- Optimized kernel evaluator (strict Quad4 / pure-Nat comparisons / split certificates) over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); all mathematical statements preserved.
import ProximityPrize.SubmissionLower.RevisedSale
set_option Elab.async false
set_option linter.all false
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

def Bounds.readyB (a : Bounds) : Bool :=
  let s := a.root + a.tick * a.z
  (s * s).ble (4 * 52152 * a.z * unit) && a.tick.ble 28 && a.mode.ble 3

def Bounds.coarserB (a c : Bounds) : Bool :=
  a.mode.beq c.mode && a.G.ble c.G && a.H.ble c.H && a.J.ble c.J &&
  a.g.ble c.g && a.h.ble c.h && a.j.ble c.j && a.z.ble c.z &&
  c.tick.ble a.tick && c.fee.ble a.fee

theorem Bounds.readyB_eq (a : Bounds) : a.readyB = true ↔ a.ready := by
  simp [Bounds.readyB, Bounds.ready, Bounds.square, Bool.and_eq_true, Nat.ble_eq, sq, and_assoc]

theorem Bounds.coarserB_eq (a c : Bounds) : a.coarserB c = true ↔ a.coarser c := by
  simp [Bounds.coarserB, Bounds.coarser, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, and_assoc]

def inspect (F : ℕ → Bounds) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,x =>
    let a := F x
    a.readyB && (a.l.beq 0 ||
      (a.coarserB (F a.l) && a.coarserB (F a.r) &&
      inspect F n a.l && inspect F n a.r))

theorem inspect_branch {F : ℕ → Bounds} {n x l r : ℕ}
    (hroot : ((F x).l.beq l && (F x).r.beq r && (F x).readyB && (F x).coarserB (F l) && (F x).coarserB (F r)) = true)
    (hl : inspect F n l = true)
    (hr : inspect F n r = true) :
    inspect F (n + 1) x = true := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at hroot
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hroot
  simp [inspect, h1, h2, h3, h4, h5, hl, hr]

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
    simp only [inspect, Bool.and_eq_true, Bool.or_eq_true, Bounds.readyB_eq, Bounds.coarserB_eq, Nat.beq_eq] at s
    obtain ⟨⟨⟨_,_⟩,hl⟩,hr⟩ := s.2.resolve_left hy
    exact (u.split hy).imp (fun t => ⟨t,n,hl⟩) (fun t => ⟨t,n,hr⟩)

theorem inspect.traces {n : ℕ} (h : inspect F n y = true) (u : Path F x y) :
    (F y).ready ∧ (F y).coarser (F x) := by
  induction n generalizing y with
  | zero => simp [inspect] at h
  | succ n ih =>
    simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,Bounds.readyB_eq,Bounds.coarserB_eq,Nat.beq_eq] at h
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
