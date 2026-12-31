import ProximityPrize.SubmissionLower.SwiftPeak
import ProximityPrize.SubmissionLower.FarePoint7112
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Tariff
def wideAxisPrice (p : Tariff) (w : Span) (a : Bounds) (i rt : Nat) : Price :=
  let r := w.r
  let f := p.tax
  let C := f.C
  let t := times a.root r
  let b := if a.z*C*C ≤ 52152*r*r*unit ∧ max 28 a.tick*r ≤ C then
      max t («over» (times (52152*r) r) C+times a.z (C-max 28 a.tick*r)) else t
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
end Iris71.Certificate.Corridor.Auction
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
namespace Program
def wideBid (m : Program) (p : Part) (k v y : Nat) :=
  if 3 < k ∧ k < 9 then
    let t := m.sheet.book p.tag
    let a := m.sheet.law.wideAxisPrice (m.sheet.window p) t (v%16) (v/16)
    let upper := m.sheet.law.hi
    extend (a.quote upper) (max t.g («over» (times t.G a.q) (upper*500000))) t.G
  else m.bid p k v y

def wideLeaf (m : Program) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.sheet.legal p k v y &&
    decide (10000000000000000 ≤ score (m.wideBid p k v y) m.sheet.rate))
def wideRun (m : Program) (s : Script) : Nat → Part → Nat → Bool
  | 0, _, _ => false
  | n+1,p,i =>
    let c := s.op i
    let t := c%4
    if t=0 then m.wideLeaf p s.kind (c/4) (s.root i)
    else
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.sheet.book p.tag).l ≠ 0) &&
        m.wideRun s n (m.sheet.child p s.kind t false) (i+1)) &&
        m.wideRun s n (m.sheet.child p s.kind t true) (i+c/4)
def wideFits (m : Program) (s : Script) := m.wideRun s 30 (m.sheet.beginAt s) 0

/-- Only the front curve uses this auxiliary height bound. The sheet stores
    the cap at row zero in the start field, which window replaces with a tick. -/
def forKind (m : Program) (k : Nat) : Program :=
  { m with sheet := { m.sheet with row :=
    if k = 11 ∧ 0 < (m.sheet.row 0).start ∧ (m.sheet.row 0).start ≤ 98 then
      fun j =>
        let r := m.sheet.row j
        { r with H := min r.H (98*unit), reverse := min r.J (98*unit) }
    else m.sheet.row } }

theorem forKind_eq (m : Program) {k : Nat} (h : k ≠ 11) : m.forKind k = m := by
  unfold forKind
  rw [if_neg fun hh => h hh.1]
end Program
inductive WideChecked (m : Program) : List Script → Prop where
  | nil : WideChecked m []
  | step {s : Script} {l : List Script} (fit : (m.forKind s.kind).wideFits s = true) (tail : WideChecked m l) :
      WideChecked m (s::l)
structure WideCertified (c : Concert) : Prop where
  free : 10000000000000000 ≤ score (c.core.free c.stop) c.core.sheet.rate
  rows : WideChecked c.core c.scripts

namespace QuickWide

private theorem eq_add (x y : Nat) : Nat.add x y = x+y := rfl
private theorem eq_sub (x y : Nat) : Nat.sub x y = x-y := rfl
private theorem eq_mul (x y : Nat) : Nat.mul x y = x*y := rfl
private theorem eq_div (x y : Nat) : Nat.div x y = x/y := rfl
private theorem eq_mod (x y : Nat) : Nat.mod x y = x%y := rfl
private theorem eq_ble (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact iff_of_eq Nat.ble_eq
private theorem eq_beq (x y : Nat) : Nat.beq x y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact iff_of_eq Nat.beq_eq

def pctN (t b y : Nat) :=
  match Nat.ble (Nat.mul 100 y) (Nat.mul (Nat.sub 100 t) b) with
  | false => b
  | true => match Nat.ble (Nat.mul 100 y) (Nat.mul t b) with
    | false => y
    | true => 0
theorem pct_eq (t b y : Nat) : pctN t b y = pct t b y := by
  unfold pctN pct
  simp only [eq_ble,eq_mul,eq_sub,←Nat.not_le]
  split <;> simp_all <;> split <;> simp_all <;> omega

def earnN (x : Quote) (a : Lot) :=
  let dt := Nat.sub a.stop x.time
  match Nat.beq a.steps 0 with
  | true => Nat.mul (Nat.div (Nat.mul a.weight dt) 100000000) (x.rate a.slot)
  | false =>
    let z := x.one a.slot
    match Nat.beq z 0 with
    | true => 0
    | false =>
      match Nat.ble 100 a.steps with
      | false =>
        let y := Nat.div (Nat.sub (Nat.mul z (Nat.mul (Nat.add a.steps 1) dt)) 1) a.denom
        let r := match Nat.ble a.steps y with | true => a.steps | false => y
        Nat.div (Nat.mul (Nat.mul x.size a.weight) r) a.steps
      | true =>
        let v := pctN (Nat.sub a.steps 100) a.denom (Nat.mul z dt)
        Nat.div (Nat.mul (Nat.mul x.size a.weight) v) a.denom

theorem pct_zero (t b : Nat) : pct t b 0 = 0 := by simp [pct]
theorem earn_eq (x : Quote) (a : Lot) : earnN x a = earned x a := by
  unfold earnN earned Quote.earned Quote.steps
  simp only [eq_mul,eq_sub,eq_add,eq_div,eq_beq,eq_ble,pct_eq]
  by_cases h : a.steps = 0
  · simp [h]
  by_cases hz : x.one a.slot = 0
  · simp [hz,h,pct_zero]
  simp only [h,hz,decide_false,↓reduceIte]
  split
  next h' =>
    simp only [decide_eq_false_iff_not] at h'
    simp only [show a.steps<100 by omega,↓reduceIte]
    split
    next ht =>
      rw [decide_eq_true_eq] at ht
      rw [Nat.min_eq_left ht]
    next ht =>
      rw [decide_eq_false_iff_not] at ht
      rw [Nat.min_eq_right (Nat.le_of_not_ge ht)]
  next h' =>
    rw [decide_eq_true_eq] at h'
    rw [if_neg (by omega)]

def pay (x : Quote) : List Lot → Nat → Bool
  | [],q => Nat.ble 10000000000000000 q
  | a::r,q =>
    match Nat.ble 10000000000000000 q with
    | true => true
    | false => match Nat.ble a.stop x.time with
      | true => pay x r q
      | false => pay x r (Nat.add q (earnN x a))

theorem pay_eq (x : Quote) (r : List Lot) (q : Nat) :
    pay x r q = decide (10000000000000000 ≤ q+(r.map (earned x)).sum) := by
  induction r generalizing q with
  | nil => simp [pay,eq_ble]
  | cons a r ih =>
    rw [pay,List.map_cons,List.sum_cons,←Nat.add_assoc,eq_ble,eq_ble]
    by_cases h : 10000000000000000 ≤ q
    · simp [h,show 10000000000000000 ≤ q+earned x a + (r.map (earned x)).sum by omega]
    by_cases ht : a.stop ≤ x.time
    · have he : earned x a = 0 := by
        simp [earned,Quote.earned,Quote.steps,Nat.sub_eq_zero_of_le ht,pct_zero]
      simp [ht,h,he,ih]
    simp [ht,h,eq_add,earn_eq,ih]

def leaf (m : Program) (p : Part) (k v y : Nat) : Bool :=
  m.vacant p k || (m.sheet.legal p k v y &&
    let x := m.wideBid p k v y
    pay x m.sheet.rate.lots (Nat.mul m.sheet.rate.main x.q))

theorem leaf_eq (m : Program) (p : Part) (k v y : Nat) :
    leaf m p k v y = m.wideLeaf p k v y := by
  simp only [leaf,Program.wideLeaf,pay_eq,score,eq_mul]
  rfl

def run (m : Program) (s : Script) : Nat → Part → Nat → Bool
  | 0,_,_ => false
  | n+1,p,i =>
    let c := s.op i
    let t := Nat.mod c 4
    match Nat.beq t 0 with
    | true => leaf m p s.kind (Nat.div c 4) (s.root i)
    | false =>
      (decide (t=1 ∨ 9 ≤ s.kind ∨ 3 < s.kind ∧ (m.sheet.book p.tag).l ≠ 0) &&
        run m s n (m.sheet.child p s.kind t false) (Nat.add i 1)) &&
        run m s n (m.sheet.child p s.kind t true) (Nat.add i (Nat.div c 4))

theorem run_eq (m : Program) (s : Script) (n : Nat) (p : Part) (i : Nat) :
    run m s n p i = m.wideRun s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [run,Program.wideRun]
    simp only [eq_beq,eq_mod,eq_div,eq_add,leaf_eq,ih]
    by_cases h : s.op i%4=0 <;> simp [h]

def good (m : Program) (s : Script) := run m s 30 (m.sheet.beginAt s) 0
theorem fits (m : Program) (s : Script) : good m s = m.wideFits s := run_eq .. 
end QuickWide
end Iris71.Certificate.Corridor.Auction.Peak
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
variable {a : Bounds} {p : Tariff} {C n i t : ℕ} {d : ℚ}
def Bounds.wideBase (a : Bounds) (C n : ℕ) :=
  let t := times a.root n
  if a.z*C*C ≤ 52152*n*n*unit ∧ max 28 a.tick*n ≤ C then
      max t («over» (times (52152*n) n) C+times a.z (C-max 28 a.tick*n)) else t

theorem wideWholeBase (a : Bounds) (hs : a.square) (ht : a.tick ≤ 35)
    (hc : 0 < C) (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val C) :
    val (a.wideBase C n) ≤ axisCost 52152 (val a.z) a.tick (val n) d := by
  have hh : (val a.root+a.tick*val a.z)^2 ≤ 4*52152*val a.z := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr hs
    push_cast at hh
    unfold val rat unit
    unfold unit at hh
    norm_num at hh ⊢
    field_simp
    linarith only [hh]
  have h₀ := (times_le _ _).trans (supportLine hh (val_nn a.z) (by norm_num) hr hd)
  unfold Bounds.wideBase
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
    have hu := times_le a.z (C-max 28 a.tick*n)
    rw [val_sub h.2,val_scale] at hu
    apply hu.trans
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right 28 a.tick)) hr.le)) (val_nn _)
  exact h₀

def Tariff.wideMore (p : Tariff) (a : Bounds) (n i t : ℕ) :=
  if a.z=0 then 0 else
    let y := if i = 0 then 0 else min (p.stripCharge a n 0 a.first) (p.stripCharge a n i t)
    times p.tax.axis (max y (a.wideBase p.tax.C n-timesUp (p.tax.lossN n) n))

theorem Tariff.wideMore_bound (hs : a.square) (ht : a.tick ≤ 35) (hc : 0 < p.tax.C)
    (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val p.tax.C) (ok : Safe p a n i t) :
    val (p.wideMore a n i t) ≤ p.lower a (max 1 i) (val n) d := by
  unfold wideMore lower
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
  exact sub_le_sub (wideWholeBase a hs ht hc hr hd he) (le_timesUp _ _)

theorem Tariff.AxisPaid.widePay {e : Entry} {w : Span}
    (ha : p.AxisPaid a e) (hs : a.square) (ht : a.tick ≤ 35) (hc : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (hw : val w.start ≤ e.t) (ok : Safe p a w.r i t) :
    val (p.wideAxisPrice w a i t).q*e.N ≤ e.Q := by
  change val (p.pay w.r (p.wideMore a w.r i t))*e.N ≤ e.Q
  rcases Nat.eq_zero_or_pos w.r with he|hr
  · rw [he];simp [Tariff.pay,hq]
  have hi : i ≤ 10 := ok.elim (fun h => by omega) (fun h => h.1)
  have h := ha _ (Span.live hw hr) _ (le_max_left 1 i) (max_le (by decide) hi) _ (fun _ hd he =>
    Tariff.wideMore_bound hs ht hc (val_pos hr) hd he ok)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ hn
  unfold Tariff.pay Tariff.receipt
  rw [if_neg hr.ne',val_min,val_max]
  exact min_le_min (Tariff.limit_bound p w.r)
    (max_le_max (Phase.cartN_le (P:=p.phase) hc hr) le_rfl)

def Bounds.wideReady (a : Bounds) :=
  a.square ∧ a.tick ≤ 35 ∧ a.mode ≤ 3
instance (a : Bounds) : Decidable a.wideReady := by unfold Bounds.wideReady Bounds.square;infer_instance

variable {a : Bounds} {p : Tariff} {e : Entry} {b : QuotePanel} {w : Span} {k i x v y : ℕ}
theorem PricedAxis.wideJet (u : PricedAxis p a e) (hs : a.wideReady)
    (hw : w.Inside e) (ha : 2 ≤ a.mode) :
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

theorem PricedAxis.wideFrontCap (u : PricedAxis p a e) (hs : a.wideReady)
    (hw : w.Inside e) (ha : a.mode ≠ 0) :
    e.h = e.H ∧ e.H ≤ val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H) := by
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
  have hcap := hh.2.ge.trans hw.H
  rw [u.kind] at hcap
  rcases show a.mode=1 ∨ a.mode=3 by omega with ha'|ha' <;>
    simpa [Bounds.family,ha'] using And.intro hh.1 hcap

end Iris71.Certificate.Corridor.Auction
end
