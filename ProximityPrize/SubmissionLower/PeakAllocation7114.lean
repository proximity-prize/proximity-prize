import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakSorted7114
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.RevisedEdges
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.PeakRedeem7114
import ProximityPrize.SubmissionLower.PeakBooks0
import ProximityPrize.SubmissionLower.PeakBooks1
import ProximityPrize.SubmissionLower.PeakBooks2
import ProximityPrize.SubmissionLower.PeakBooks3
import ProximityPrize.SubmissionLower.PeakBooks4
import ProximityPrize.SubmissionLower.PeakBooks5
import ProximityPrize.SubmissionLower.PeakBooks6
import ProximityPrize.SubmissionLower.PeakBooks7
import ProximityPrize.SubmissionLower.PeakBooks8
import ProximityPrize.SubmissionLower.PeakBooks9
import ProximityPrize.SubmissionLower.PeakBooks10
import ProximityPrize.SubmissionLower.PeakBooks11
import ProximityPrize.SubmissionLower.PeakCeiling7114
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedGates
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
variable {p : Tariff} {w : Span} {e : Entry} {k l u cap top q : ℕ} {m : Program} {x : Part} {v y : ℕ}

def supplement (a : Price) (k l u upper : ℕ) : Price :=
  let fee := if k=9 then 417619641 else 265*unit
  let sz := max (portion unit fee) (portion a.q (upper*500000))
  let b := max a.direct (u+times (l/2) sz)
  {a with direct := b, h := if k=9 then 0 else b, fee := fee}

theorem supplement_ok (f : Curve p w e k l u cap top q) (c : Component p w e)
    (ht : top = if k=9 then 417619641 else 265*unit) :
    (supplement (p.direct w k l u cap top q) k l u p.hi).Covers e := by
  let a := p.direct w k l u cap top q
  let sz := max (portion unit top) (portion q (p.hi*500000))
  have b := f.covers c
  have hs : val unit*e.N ≤ e.N := by norm_num [unit,val,rat]
  have hq : e.Q ≤ value (p.hi*500000) := c.pay.trans_eq (by unfold value rat;push_cast;ring)
  have hc : val sz*e.N ≤ 1 := more_portion (portion_bound c.points hs f.population)
    (portion_bound c.points f.child hq)
  have hd : val (max a.direct (u+times (l/2) sz))*e.N ≤ e.H := by
    apply maximum c.points b.direct
    rw [val_add,add_mul]
    have hl := mul_le_mul_of_nonneg_right (times_le (l/2) sz) c.points
    rw [mul_assoc] at hl
    have hv := hl.trans (mul_le_mul_of_nonneg_left hc (val_nn _))
    linarith only [hv,f.under,f.g,val_half l]
  unfold supplement
  dsimp only
  rw [←ht]
  refine ⟨b.nonneg,b.late,b.child,b.base,?_,hd,b.reverse,b.jet,b.height,f.population,b.first,?_⟩
  · change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hd.trans_eq (f.front (by assumption)).1.symm
  change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N ≤ val (if k=10 then w.h else if k=11 then w.J else w.H)
  split
  · simp only [val_zero,zero_mul]
    exact val_nn _
  exact hd.trans (f.front (by assumption)).2

theorem curve_cover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) : (m.price x k v y).Covers e := by
  by_cases hw : k ≤ 11
  · have hx : ¬k ≤ 3 := by omega
    have hy : ¬k < 9 := by omega
    simp only [Evaluated,if_neg hx,if_neg hy,numbers,if_pos hw] at h
    unfold Program.price
    simp only [if_pos (And.intro hk hw),Sheet.ticket,if_neg hx,if_neg hy,Tariff.curvePrice,if_pos hw]
    exact supplement_ok h c rfl
  simp only [Program.price,if_neg (show ¬(9 ≤ k ∧ k ≤ 11) by omega)]
  exact h.covers c

def Uses (k : ℕ) := k=10 ∨ 12 ≤ k
instance (k : ℕ) : Decidable (Uses k) := by unfold Uses;infer_instance

def ordinaryGrade (k : ℕ) (e : Entry) : Entry :=
  {e with family := if k = 10 then .front else e.family}

theorem ordinaryGrade.other (h : k ≠ 10) : ordinaryGrade k e = e := by
  simp [ordinaryGrade,h]

private theorem cover_front {a₀ : Price} (a : a₀.Covers e) (hh : e.h = e.H) :
    (Program.ordinaryPrice 10 a₀).Covers (ordinaryGrade 10 e) := by
  simp only [Program.ordinaryPrice,if_pos rfl]
  refine ⟨a.nonneg,a.late,a.child,?_,a.left.trans_eq hh,a.direct,a.reverse,?_,
    a.height.trans_eq hh,a.fee,?_,a.second⟩
  · change value 0 * e.N ≤ 0
    simp [value,rat]
  · change value 0 ≤ 0
    exact val_zero.le
  change value 0 * e.N ≤ _
  rw [show value 0 = 0 by norm_num [value,rat],zero_mul]
  exact val_nn _

theorem ordinary_cover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    (Program.ordinaryPrice k (m.price x k v y)).Covers (ordinaryGrade k e) := by
  have a := curve_cover (m:=m) hk h c
  by_cases he : k = 10
  · subst k
    simp only [Evaluated,if_neg (show ¬10 ≤ 3 by decide),if_neg (show ¬10 < 9 by decide)] at h
    have hh : e.h = e.H := (h.front (by decide)).1
    exact cover_front a hh
  rw [ordinaryGrade.other he,Program.ordinaryPrice,if_neg he]
  exact a

theorem curve_bid (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.bid x k v y) (ordinaryGrade k e) (if Uses k then e.G else 0) := by
  have a := (curve_cover (m:=m) hk h c).applies c.pay
  have aa := (ordinary_cover (m:=m) hk h c).applies c.pay
  simp only [Program.bid,if_neg (show ¬(3 < k ∧ k < 9) by omega),Uses]
  split
  · next hu =>
      have hb : value (m.price x k v y).g * e.N ≤ e.g := (curve_cover (m:=m) hk h c).base
      simp only [Evaluated,if_neg (show ¬k ≤ 3 by omega),if_neg (show ¬k < 9 by omega)] at h
      exact apply_extended aa (hb.trans_eq (h.jet (by omega)).1) h.g
  next hu =>
    rw [ordinaryGrade.other (show k ≠ 10 by omega)]
    exact apply_extended a (by simp [value,rat]) (by simp [value,rat])

theorem axis_bid (hk : 3 < k) (hu : k < 9) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.bid x k v y) e e.G := by
  have a := (h.covers c).applies c.pay
  simp only [Program.bid,Program.price,if_pos (And.intro hk hu),if_neg (show ¬(9 ≤ k ∧ k ≤ 11) by omega)]
  simp only [Evaluated,if_neg (not_le.mpr hk),if_pos hu] at h
  simp only [Sheet.ticket,if_neg (not_le.mpr hk),if_pos hu] at a ⊢
  exact apply_extended a (maximum c.points h.base ((c.share h.debit _).trans h.degree)) h.degree
end Iris71.Certificate.Corridor.Auction.Peak
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
variable {c : Concert} {e : Entry} {k x : ℕ}
structure Layout (c : Concert) : Prop where
  forest : c.core.sheet.book = boundsPeak
  flags : c.core.flags = flagsPeak
  direct : c.core.screened = false
  index : c.scripts.all (fun s => decide (3 < s.kind → s.kind < 9 → s.first = rootOf s.kind)) = true

private theorem add_layout {i : Bin} {l : List Bin}
    (h : Layout (venue i)) (t : ∀ j ∈ l, Layout (venue j)) :
    ∀ j ∈ i::l, Layout (venue j) := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem layouts : ∀ i ∈ bp0 :: peakLane, Layout (venue i) := by
  exact
    add_layout (i:=bp0) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp1) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp2) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp3) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp4) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp5) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp6) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp7) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp8) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp9) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp10) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp11) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp12) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp13) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp14) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp15) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp16) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp17) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp18) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp19) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp20) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp21) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp22) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp23) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp24) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp25) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp26) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp27) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp28) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp29) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp30) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp31) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp32) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp33) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp34) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp35) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp36) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp37) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp38) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp39) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp40) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp41) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp42) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp43) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp44) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp45) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp46) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp47) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp48) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp49) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp50) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp51) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp52) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp53) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp54) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp55) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    add_layout (i:=bp56) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    fun _ h => by simp at h

theorem minorPeak {s : Script} {Q : ℕ → Prop} (hs : s ∈ c.scripts) (hd : s.kind ≤ 3)
    (pay : e.Q ≤ rat 200 c.core.sheet.law.hi)
    (h : Assessment c.core.sheet s e Q) : Peak.Classified c e 0 := by
  refine Or.inr ⟨s,hs,Q,⟨h.split,h.cap,?_,?_⟩,h.start⟩
  · intro p hp
    simp [Program.vacant,Sheet.vacant,hd,not_lt.mpr hd]
  intro p v y hp hy
  have ok := (h.route.prices p v y hp hy).applies pay
  have he : ¬ (9 ≤ s.kind ∧ s.kind ≤ 11) := by omega
  have hh : ¬ (s.kind=10 ∨ 12 ≤ s.kind) := by omega
  simp only [Program.bid,Program.price,if_neg he,if_neg hh,
    if_neg (show ¬(3 < s.kind ∧ s.kind < 9) by omega)]
  exact apply_extended ok (by simp [value,rat]) (by simp [value,rat])

theorem minor (h : Observed c.panel e) (a : c.panel.well = true)
    (hk : k ∈ kinds) (hu : k ≤ 3) (f : FixedCase c.panel.sheet.law e k) : Classified c e 0 := by
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hk
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine minorPeak (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ v => h.component v
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  exact h.fixed a hw f

theorem small (h : Observed c.panel e) (a : c.panel.well = true)
    (f : Small c.panel.sheet.law.phase e) : Classified c e 0 := by
  cases f with
  | front hf he => exact minor h (k:=1) a (by decide) (by decide) ⟨fun _ => he,by simp,by simp⟩
  | back hf he => exact minor h (k:=2) a (by decide) (by decide) ⟨by simp,fun _ => he,by simp⟩
  | proper hf he => exact minor h (k:=3) a (by decide) (by decide) ⟨by simp,by simp,fun _ _ => ⟨hf,he⟩⟩


theorem curve {s : Script} {P : ℕ → Prop} (hs : s ∈ c.scripts) (hk : 9 ≤ s.kind)
    (f : Assessment c.core.sheet s e P) : Classified c (ordinaryGrade s.kind e) (if Uses s.kind then e.G else 0) := by
  have old {x : Part} (hx : x.Holds c.core.sheet s.kind P (ordinaryGrade s.kind e)) :
      x.Holds c.core.sheet s.kind P e :=
    ⟨hx.order,hx.stop,hx.before,hx.after,hx.path,hx.near,hx.far⟩
  refine Or.inr ⟨s,hs,P,⟨f.split,fun x hx => f.cap x (old hx),?_,?_⟩,
    ⟨f.start.order,f.start.stop,f.start.before,f.start.after,f.start.path,f.start.near,f.start.far⟩⟩
  · intro x hx
    simp [Program.vacant,f.route.occupied (old hx),not_lt.mpr hk]
  exact fun x v y hx hl => curve_bid (m:=c.core) hk (f.rate x v y (old hx) hl) (f.component x (old hx))

theorem profile (h : Observed c.panel e) (a : c.panel.well = true)
    (u : Profile c.panel.sheet.law e k) : Classified c (ordinaryGrade k e) (if Uses k then e.G else 0) := by
  have hk := u.first
  have hl := u.last
  have hmem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hmem
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine curve (e:=e) (P:=fun _ => True) hs hk ⟨?_,?_,?_,?_,?_,?_⟩
  · have hc := (h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
    have hh : e.G ≤ val (2*(c.panel.sheet.row c.panel.sheet.n).C) := by
      rw [val_scale];norm_num;linarith only [hc,h.low]
    exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun _ => u.minDegree,fun _ => hh⟩
  · intro i _ h';omega
  · exact fun _ v _ => u.cap (h.window v) h.low
  · intro t _ _ ht;omega
  · exact fun _ v => h.component v
  exact fun _ _ _ hw he => h.direct a u hw he


structure Alerts (c : Concert) (e : Entry) (x : ℕ) : Prop where
  third : (flagsPeak x).testBit 1 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.J ≤ val (c.core.sheet.row j).J
  second : (flagsPeak x).testBit 2 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.H ≤ val (c.core.sheet.row j).J
  pair : (flagsPeak x).testBit 3 = true → c.core.screened = true → val 900001 < e.t

def Along (x i : ℕ) := Path boundsPeak x i ∧ i < 9920

theorem Along.next {i : ℕ} (h : Along x i) (hl : (boundsPeak i).l ≠ 0) :
    Along x (boundsPeak i).l ∨ Along x (boundsPeak i).r := by
  have branches := (of_decide_eq_true (allN_eq.mp sortedPeak i h.2)).2 hl
  exact (h.1.split hl).imp (fun a => ⟨a,branches.1.1⟩) (fun a => ⟨a,branches.2.1⟩)

theorem axis (h : Observed c.panel e) (ha : c.panel.well = true) (cfg : Layout c)
    (hk : 4 ≤ k) (hu : k ≤ 7) (route : Path boundsPeak x (rootOf k))
    (u : PricedAxis c.core.sheet.law (boundsPeak x) e) (alert : Alerts c e x) :
    Classified c e e.G := by
  have mem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hm,rfl⟩ := QuotePanel.script ha mem
  have hf : s.first = rootOf s.kind := (of_decide_eq_true
    (List.all_eq_true.mp cfg.index s hm)) hk (by omega)
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup ha
  have beginPath : Along x s.first := by rw [hf];exact ⟨route,by unfold rootOf;split_ifs <;> decide⟩
  have hb (i : ℕ) (hi : Along x i) :
      (c.core.sheet.book i).ready ∧ PricedAxis c.core.sheet.law (c.core.sheet.book i) e := by
    obtain ⟨hr,hv,_⟩ := child hi.1 hi.2
    rw [cfg.forest]
    exact ⟨hr,u.parent h.count hv⟩
  refine Or.inr ⟨s,hm,Along x,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i _ _ hi
    rw [cfg.forest]
    exact hi.next
  · intro t _ ht;omega
  · intro t ht
    have hw := h.window ht
    have he := (hb _ ht.path).2
    have hp := he.possible hw
    have sub := (child ht.path.1 ht.path.2).2.2
    have hj (hf : (flagsPeak t.tag).testBit 1 = true) :
        (c.core.sheet.book t.tag).J ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.other.trans (alert.third (sub.back hf) t.j ht.stop ht.after))
    have hh (hf : (flagsPeak t.tag).testBit 2 = true) :
        (c.core.sheet.book t.tag).H ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.height.trans (alert.second (sub.front hf) t.j ht.stop ht.after))
    have hp' (hf : (flagsPeak t.tag).testBit 3 = true) (ha : c.core.screened = true) :
        900001 < (c.core.sheet.window t).time :=
      lt_of_not_ge fun h₀ => (alert.pair (sub.pair hf) ha).not_ge (hw.right.trans (val_le.mpr h₀))
    simp only [Program.vacant,Sheet.vacant,if_neg (show ¬s.kind ≤ 3 by omega),if_pos (show s.kind < 9 by omega),
      hp,Bool.not_true,cfg.flags,Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_false_iff_not]
    <;> simp_all only [Bool.false_eq_true,not_false_eq_true,true_and,not_lt,not_le]
    <;> aesop
  · intro t v y hv hl
    refine axis_bid (m:=c.core) (by omega) (by omega) ?_ (h.component hv)
    have h₁ : ¬ s.kind ≤ 3 := by omega
    have h₂ : s.kind < 9 := by omega
    simp only [Evaluated,if_neg h₁,if_pos h₂]
    simp only [Sheet.legal,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
    have ok : Safe c.core.sheet.law (c.core.sheet.book t.tag) (c.core.sheet.window t).r (v%16) (v/16) :=
      hl.imp (fun c => c.1) (fun c => c.2)
    obtain ⟨hr,he⟩ := hb _ hv.path
    refine ⟨?_,he.limit,he.degree,
      he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.window hv),he.frontCap hr (h.window hv)⟩
    by_cases hz : (c.core.sheet.book t.tag).z = 0
    · simp only [Tariff.axisPrice,if_pos hz]
      exact h.plain.local (w:=c.core.sheet.window t) hc h.count h.debit hv.before (fun _ => val_zero.le)
    exact (he.paid hz).pay hr.1 hr.2.1 hc h.count h.debit hv.before ok

  exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,beginPath,fun l => by omega,fun l => by omega⟩
end Iris71.Certificate.Corridor.Auction.Peak
end
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def capped (a : Lot) (n : ℕ) :=
  if a.steps < 100 then squeeze a n
  else if 100*n ≤ (200-a.steps)*a.denom then ceiling (a.weight*100000000*n) a.denom
  else a.price
def reduced (f : ℕ → ℕ) (a : Lot) :=
  if a.slot = 0 ∧ 0 < f a.stop then min a.price (capped a (f a.stop)) else a.price
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {a : Lot} {s : Scheme}
variable {n : ℕ} {f : ℕ → ℕ}

theorem cap_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    ∑ i ∈ I, collect a (r i) ≤ budget (capped a n) := by
  by_cases hs : a.steps < 100
  · simpa only [capped,collect,if_pos hs] using shrink h hd hi
  rw [capped,if_neg hs]
  split
  case isFalse => exact total h hd ht
  rename_i he
  have hm : 100*budget n ≤ (100-(↑(a.steps-100 : ℕ) : ℚ))*budget a.denom := by
    have hu := Nat.cast_le (α:=ℚ) |>.mpr he
    have h₀ : 100 ≤ a.steps := by omega
    have h₁ : a.steps ≤ 200 := by omega
    unfold budget
    push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at hu ⊢
    linarith only [hu]
  have bound : ∑ i ∈ I, credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay (r i)) ≤ budget n := by
    apply le_trans _ hi
    apply sum_le_sum
    intro i ii
    have hp : a.pay (r i) ≤ budget n := (single_le_sum h.1 ii).trans hi
    rw [credit,if_neg (by linarith only [hm,hp])]
    split
    · exact le_rfl
    exact h.1 i ii
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left bound (Dual.val_nn a.weight))
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (ceil_ge (a.weight*100000000*n) a.denom hd)
  change value a.weight * budget n ≤ _
  unfold budget value rat
  push_cast at hq ⊢
  linarith only [hq]

def Trim (f : ℕ → ℕ) (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  a.slot = 0 → 0 < f a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (f a.stop)
theorem trim_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) (hr : Trim f a I r) :
    ∑ i ∈ I, collect a (r i) ≤ budget (reduced f a) := by
  unfold reduced
  split
  · rename_i hp
    rcases le_total a.price (capped a (f a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total h hd ht
    rw [min_eq_right hy]
    exact cap_bound h hd ht (hr hp.1 hp.2)
  exact total h hd ht

theorem reduce_all {l : List Lot}
    (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150)
    (ht : ∀ a ∈ l, Trim f a I r) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map (reduced f)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (reduced f a+(l.map (reduced f)).sum) =
      budget (reduced f a)+budget (l.map (reduced f)).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    apply add_le_add _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (fun j hj => ht j (List.mem_cons_of_mem _ hj)))
    apply trim_bound (h a (by simp)) ha.1 ha.2
    intro he hp
    have hh := ht a (by simp) he hp
    simp only [he,row,show (0:ℕ) ≠ 4 by decide,if_neg] at *
    exact hh

theorem combined {upper n : ℕ} {x : ℚ}
    (hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i))
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => collect a (row (r i) (z i) a.slot))).sum) ≤ budget n) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main*upper*500000 + n) := by
  have hu := sum_le_sum hc
  unfold charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget n = budget (s.main * upper * 500000 + n) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual Settlement ExtraJet
structure Plan where
  range : ExtraJet.Range
  root : ℕ → ℕ
  table : Rows
  quota : ℕ → ℕ
  proof : PeakComplete range 11431922 root table
/-- Each window pays the full price of its lots in both regimes. -/
def selectPlan (_ : Bin) : Option Plan := none
def tax : Option Plan → ℕ → ℕ
  | some p => p.quota
  | none => fun _ => 0
def fits (c : ExtraJet.Range) (i j : Bin) :=
  0 < c.n ∧ 0 < c.q ∧ 215000 < c.top ∧ c.top-215000 ≤ c.first ∧
  i.stop ≤ c.top ∧ c.q ≤ i.lo ∧ c.first ≤ i.gap ∧ j.gap ≤ c.gap
instance (c : ExtraJet.Range) (i j : Bin) : Decidable (fits c i j) := by unfold fits;infer_instance
def ready (i j : Bin) : Option Plan → Bool
  | none => true
  | some p => decide (fits p.range i j) && (sale i).lots.all
      (fun a => if a.slot=0 ∧ 0 < p.quota a.stop then
          pulse p.table a.stop (p.quota a.stop) else true)
def totalDue (i : Bin) := (sale i).main * i.hi * 500000 +
  ((sale i).lots.map (reduced (tax (selectPlan i)))).sum
def ceilingOk (i j : Bin) := budget (totalDue i) + wide (mkFrame 11431922 15480 i j) < 26494/100
instance (i j : Bin) : Decidable (ceilingOk i j) := by unfold ceilingOk;infer_instance
def approved (i j : Bin) :=
  ready i j (selectPlan i) && decide (100000000 ≤ (sale i).main ∧ ceilingOk i j)
def allApproved := (bp0::peakLane).all fun i => (bp0::peakLane).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then approved i j else true
theorem ok : allApproved = true := by decide +kernel

variable {i j : Bin}
theorem lookup (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane)
    (adj : i=j ∨ i.hi=j.lo) :
    ready i j (selectPlan i) = true ∧ 100000000 ≤ (sale i).main ∧ ceilingOk i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo=j.lo ∨ i.hi=j.lo := adj.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,approved,Bool.and_eq_true,decide_eq_true_eq] using h

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Module Iris71.Geo
variable {N : Net Ω (Fin 5)} {G C : ℕ} {L : Layers (value 11431922)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {fees : ℕ → ℕ → Prop}
theorem shadow (reg : Register N C (15480/1000) i pool b r)
    (sv : WindowSurvey N G C (15480/1000) L)
    (loc : Located N C L fees (bp0::peakLane) i j)
    (src : FourSources Interval.billPeak N C L i pool r)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) :
    ∀ a ∈ (sale i).lots, Trim (tax (selectPlan i)) a pool r := by
  have ha := (lookup loc.row loc.chosen loc.adjacent).1
  cases he : selectPlan i with
  | none =>
    intro a _ _ h
    exact (Nat.lt_irrefl _ h).elim
  | some p =>
    rw [he] at ha
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ha
    have base : PeakSource N C L pool (fun P => (r P).g) (fun P => (r P).t) (fun P => (r P).N)
        (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.mgPeak :=
      ⟨src.g,loc.lower,t,Interval.billPeak.gv⟩
    have times : Mass pool (fun P => (r P).g) (fun P => (r P).t) (value 215000) (value p.range.top) :=
      ⟨src.g.nonneg,reg.time,fun P hp => (reg.stop P hp).trans (Dual.val_le.mpr ha.1.2.2.2.2.1)⟩
    have valid : Valid p.range (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) := by
      obtain ⟨hn,hq,hl,he',ht,hlo,hg,hj⟩ := ha.1
      exact ⟨hn,hq,hl,he',(clock_range loc.valid).2.1,
        Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(rat_le (by decide : 0 < 200)).mpr hlo,
        Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩
    intro a hm h₀ hp
    change 0 < p.quota a.stop at hp
    have h := List.all_eq_true.mp ha.2 a hm
    simp only [h₀,hp,true_and,if_true] at h
    unfold Lot.pay
    simp only [h₀,coord]
    exact p.proof.moment sv valid base times h
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem weighted {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11431922 15480 i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame 11431922 15480 i j)) ∧
      (∀ b ∈ (sale i).lots, Trim (tax (selectPlan i)) b I r)) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOk i hi
  change legal (sale i) i.hi (peakCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (sale i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (sale i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  obtain ⟨_,spare,hw⟩ := lookup hi hj hadj
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (peakCost i) := by
      rw [← hv.1.1]
      exact hu _ (collect_all hgrid ok)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (totalDue i) := hu _ (reduce_all hgrid ok ht)
  unfold ceilingOk at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction.Peak
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


theorem peak_screen : checkList (bp0::peakLane) 11431922 15480 = true := by decide +kernel
structure PeakReport (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11431922))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : Ideal R → Bool
  z : Ideal R → ℚ
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (15480/1000) kept cut pick P).N)
  reg : Register N C (15480/1000) i (sponsors N C i kept cut) active (registerRow N C i (15480/1000) kept cut pick)
  src : FourSources Interval.billPeak N C L i (sponsors N C i kept cut) (registerRow N C i (15480/1000) kept cut pick)
  grid : ∀ a ∈ (Peak.sale i).lots, GridBound (sponsors N C i kept cut)
    (fun P => Peak.row (registerRow N C i (15480/1000) kept cut pick P) (z P) a.slot) a
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venue i)
    (registerRow N C i (15480/1000) kept cut pick P) (z P)

theorem PeakReport.bound {tab : Layers (value 11431922)}
    (r : PeakReport N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  refine Peak.weighted s.located.row s.located.chosen s.located.adjacent hs ?_ (fun P hp => Peak.quotes s.located.row (r.classified P hp)) hx hq.le ?_
  · intro a ha
    obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid a ha
    exact Lot.of_grid hg hm hc
  rcases sel.balance s hs peak_screen u hh hn r.debit
    (by norm_num [Frame.fixedCharge,mkFrame]) with h|⟨tag,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h,Peak.shadow r.reg s.survey s.located r.src tag⟩

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def PeakReported : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11431922)} {i j : Bin},
    Selection N (c*15480) (c*1000) (15480/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (PeakReport N (c*1000) tab i t cut)

theorem no_peak (funded : PeakReported) : ¬ Peak7114 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift,c,N,tab,i,j,sel,safe,hits⟩
  obtain ⟨cut,chosen⟩ := chooseCut (c*1000) (gateTime j) hits
  obtain ⟨ledger⟩ := funded u hn hl ht hs hm h5 h6 lift sel safe hits cut chosen
  exact ledger.bound chosen sel safe u ⟨by omega,by omega⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
set_option backward.isDefEq.respectTransparency false

def Enrolled (i : Bin) := ∃ m, Stamped m i (venue i).core.sheet

private theorem add_book {i : Bin} {l : List Bin} (h : Enrolled i) (t : ∀ j ∈ l, Enrolled j) :
    ∀ j ∈ i::l, Enrolled j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem enrolled : ∀ i ∈ bp0 :: peakLane, Enrolled i := by
  exact
    add_book (i:=bp0) ⟨pkg0,verified0⟩ <|
    add_book (i:=bp1) ⟨pkg1,verified1⟩ <|
    add_book (i:=bp2) ⟨pkg2,verified2⟩ <|
    add_book (i:=bp3) ⟨pkg3,verified3⟩ <|
    add_book (i:=bp4) ⟨pkg4,verified4⟩ <|
    add_book (i:=bp5) ⟨pkg5,verified5⟩ <|
    add_book (i:=bp6) ⟨pkg6,verified6⟩ <|
    add_book (i:=bp7) ⟨pkg7,verified7⟩ <|
    add_book (i:=bp8) ⟨pkg8,verified8⟩ <|
    add_book (i:=bp9) ⟨pkg9,verified9⟩ <|
    add_book (i:=bp10) ⟨pkg10,verified10⟩ <|
    add_book (i:=bp11) ⟨pkg11,verified11⟩ <|
    add_book (i:=bp12) ⟨pkg12,verified12⟩ <|
    add_book (i:=bp13) ⟨pkg13,verified13⟩ <|
    add_book (i:=bp14) ⟨pkg14,verified14⟩ <|
    add_book (i:=bp15) ⟨pkg15,verified15⟩ <|
    add_book (i:=bp16) ⟨pkg16,verified16⟩ <|
    add_book (i:=bp17) ⟨pkg17,verified17⟩ <|
    add_book (i:=bp18) ⟨pkg18,verified18⟩ <|
    add_book (i:=bp19) ⟨pkg19,verified19⟩ <|
    add_book (i:=bp20) ⟨pkg20,verified20⟩ <|
    add_book (i:=bp21) ⟨pkg21,verified21⟩ <|
    add_book (i:=bp22) ⟨pkg22,verified22⟩ <|
    add_book (i:=bp23) ⟨pkg23,verified23⟩ <|
    add_book (i:=bp24) ⟨pkg24,verified24⟩ <|
    add_book (i:=bp25) ⟨pkg25,verified25⟩ <|
    add_book (i:=bp26) ⟨pkg26,verified26⟩ <|
    add_book (i:=bp27) ⟨pkg27,verified27⟩ <|
    add_book (i:=bp28) ⟨pkg28,verified28⟩ <|
    add_book (i:=bp29) ⟨pkg29,verified29⟩ <|
    add_book (i:=bp30) ⟨pkg30,verified30⟩ <|
    add_book (i:=bp31) ⟨pkg31,verified31⟩ <|
    add_book (i:=bp32) ⟨pkg32,verified32⟩ <|
    add_book (i:=bp33) ⟨pkg33,verified33⟩ <|
    add_book (i:=bp34) ⟨pkg34,verified34⟩ <|
    add_book (i:=bp35) ⟨pkg35,verified35⟩ <|
    add_book (i:=bp36) ⟨pkg36,verified36⟩ <|
    add_book (i:=bp37) ⟨pkg37,verified37⟩ <|
    add_book (i:=bp38) ⟨pkg38,verified38⟩ <|
    add_book (i:=bp39) ⟨pkg39,verified39⟩ <|
    add_book (i:=bp40) ⟨pkg40,verified40⟩ <|
    add_book (i:=bp41) ⟨pkg41,verified41⟩ <|
    add_book (i:=bp42) ⟨pkg42,verified42⟩ <|
    add_book (i:=bp43) ⟨pkg43,verified43⟩ <|
    add_book (i:=bp44) ⟨pkg44,verified44⟩ <|
    add_book (i:=bp45) ⟨pkg45,verified45⟩ <|
    add_book (i:=bp46) ⟨pkg46,verified46⟩ <|
    add_book (i:=bp47) ⟨pkg47,verified47⟩ <|
    add_book (i:=bp48) ⟨pkg48,verified48⟩ <|
    add_book (i:=bp49) ⟨pkg49,verified49⟩ <|
    add_book (i:=bp50) ⟨pkg50,verified50⟩ <|
    add_book (i:=bp51) ⟨pkg51,verified51⟩ <|
    add_book (i:=bp52) ⟨pkg52,verified52⟩ <|
    add_book (i:=bp53) ⟨pkg53,verified53⟩ <|
    add_book (i:=bp54) ⟨pkg54,verified54⟩ <|
    add_book (i:=bp55) ⟨pkg55,verified55⟩ <|
    add_book (i:=bp56) ⟨pkg56,verified56⟩ <|
    fun j hj => by simp at hj
end Iris71.Certificate.Corridor.Auction.Peak
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


structure PeakAllocation (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11431922))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  full : kept = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  z : Ideal R → ℚ
  dirs : ActiveDirections Interval.billPeak (sponsors N C i kept cut) (registerRow N C i (15480/1000) kept cut pick)
  sites : ∀ P ∈ sponsors N C i kept cut,
    (registerRow N C i (15480/1000) kept cut pick P).g ≠ 0 →
      Weak.Site baseProjection Interval.billPeak.g P
  fifth : Peak.Fifth L i (sponsors N C i kept cut) (registerRow N C i (15480/1000) kept cut pick) z
  zbound : ∀ P ∈ sponsors N C i kept cut, z P ≤ 2*(registerRow N C i (15480/1000) kept cut pick P).H
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venue i)
    (registerRow N C i (15480/1000) kept cut pick P) (z P)


theorem PeakAllocation.report {tab : Layers (value 11431922)}
    (r : PeakAllocation N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card) :
    Nonempty (PeakReport N C tab i Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub := r.full.subset
  have q : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  have inv := q.invoices u hn hh (d:=76142) (.inl ⟨by omega,rfl⟩) Interval.mgPeak
    (by norm_num [Interval.mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,Interval.mgPeak,Settlement.scale])
    (15480/1000) r.pick
  have reg := q.register (15480/1000) r.pick s.located.gap
  have sg : baseProjection.Rebates Interval.billPeak.g (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (15480/1000) r.kept cut r.pick P).g) := by
    apply Weak.rebates_g (ax:=isAxis)
      (by norm_num [Interval.billPeak,Interval.mgPeak,topRate]) rfl
      (by norm_num [Interval.billPeak,Interval.mgPeak,Dual.V])
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Dual.Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨reg.parent P hp hn,?_,r.sites P hp hw⟩
    unfold Dual.Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction
  have src := reg.sources s.survey s.located
    (show Screening Interval.billPeak _ _ from ⟨inv,r.dirs.base,r.dirs.projected⟩) sg
    (firstProjection.lens.rebate_free (by norm_num [Interval.billPeak,Interval.mhPeak]))
  have paid := q.peak_net_total s peak_limits hs.2.1 r.pick
  have debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (15480/1000) r.kept cut r.pick P).N) := by
    unfold remain jobs
    rw [r.full] at paid ⊢
    exact paid
  obtain ⟨m,st⟩ := Peak.enrolled i s.located.row
  refine ⟨⟨r.kept,sub,r.pick,_,r.z,debit,reg,src,?_,r.classified⟩⟩
  rw [← (Peak.all_ready i s.located.row).sale_eq]
  exact st.receipt s src reg r.fifth r.zbound
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def PeakAllocated : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11431922)} {i j : Bin},
    Selection N (c*15480) (c*1000) (15480/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (PeakAllocation N (c*1000) tab i t cut)


theorem peak_report (alloc : PeakAllocated) : PeakReported := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  obtain ⟨r⟩ := alloc u hn hl hu hs hm h5 h6 lift s safe hits cut chosen
  exact r.report chosen s safe u ⟨by omega,by omega⟩ hu hn
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {v : Family}


open Auction.Peak Iris71.Certificate.Interval
variable {c : Concert}

theorem Measured.minorPeak (h : Measured c.panel r) (a : c.panel.well = true)
    (side : val c.panel.sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    Peak.Classified c r 0 := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Peak.minorPeak (c:=c) (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=c.panel.sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega


def FifthUse (P : Ideal R) (r : Entry) (z : ℚ) :=
  z ≠ 0 → P ≠ ⊥ ∧ z = r.G ∧ baseProjection.Screen mZPeak P ∧ mZPeak.f*z ≤ r.N ∧
    Weak.ZSite baseProjection mZPeak P

structure ValueAt (c : Concert) (P : Ideal R) (r : Entry) (z : ℚ) : Prop where
  grade : AdmitGrade billPeak P r
  site : r.g ≠ 0 → Weak.Site baseProjection billPeak.g P
  extra : FifthUse P r z
  bounded : z ≤ 2*r.H
  route : Peak.Classified c r z

def ChoiceAt (c : Concert) (P : Ideal R) (r : Entry) :=
  ∃ (v : Family) (z : ℚ), (P = ⊥ → v = .base) ∧ ValueAt c P (WithGrade r v) z

theorem Measured.choosePeak (h : Measured c.panel r) (a : c.panel.well = true)
    (side : r.t < val c.stop → val c.core.sheet.law.tax.s * r.Q ≤ r.H)
    (handle : OpenGroup c.panel r → ChoiceAt c P r) : ChoiceAt c P r := by
  let b := c.panel
  have base (hk : Peak.Classified c (WithGrade r .base) 0) : ChoiceAt c P r := by
    refine ⟨.base,0,fun _ => rfl,?_,fun h => (h rfl).elim,?_,?_,hk⟩
    · simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
    · exact fun h₀ => (h₀ rfl).elim
    exact mul_nonneg (by norm_num) h.height
  have free (hh : val b.free.q*r.N ≤ r.Q) : ChoiceAt c P r := by
    have hv : r.N ≤ Dual.val (265*Dual.unit) := by rw [val_whole];norm_num;exact h.ceiling
    have hz : val 0*r.N=0 := by simp
    have hh' : val 0*r.N ≤ val 0 := hz.le.trans val_zero.ge
    have ok : b.free.Covers (WithGrade r .base) :=
      ⟨h.count,h.stop,hh,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
       val_zero.le,val_zero.le,hv,hh',hh'⟩
    apply base
    left
    exact apply_extended (ok.applies h.pay) (by simp [value,rat]) (by simp [value,rat])
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact free cost
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine free ?_
    simp only [QuotePanel.free]
    exact hv
  have hm (v : Family) : Measured c.panel (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact base ((hm .base).minorPeak (c:=c) a (side he) (kind:=1) (.inl rfl)
      (fun _ => hf) (by intro;omega))
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact base ((hm .base).minorPeak (c:=c) a (side he) (kind:=2) (.inr rfl)
      (by intro;omega) (fun _ => hb))
  exact handle ⟨cost,he,hf,hb⟩
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual
theorem accumulated {pool : Finset (Ideal R)} {active : Ideal R → Bool} {row : Ideal R → Entry}
    {weights : Ideal R → ℚ} {tab : Layers (value 11431922)}
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (reg : Register N C (15480/1000) i pool active row)
    (inv : Lens.Invoices mgPeak pool id (fun P => (row P).N))
    (ok : ∀ P ∈ pool, FifthUse P (row P) (weights P)) :
    Peak.Fifth tab i pool row weights := by
  have ss := s.survey
  have thin := Lens.flight_thin
  have hy : baseProjection.coeff * 3 ≤ mZPeak.Y := by norm_num [baseProjection,mZPeak]
  have hc : baseProjection.Compatible mZPeak (15480/1000) := by
    constructor <;> norm_num [baseProjection,mZPeak,topRate,Dual.V]
  have hz : Lens.Invoices mZPeak pool id (fun P => (row P).N) := inv
  have free : baseProjection.Rebates mZPeak pool id weights := by
    apply Weak.rebates_z (ax:=active)
      (by norm_num [mZPeak,topRate]) rfl (by norm_num [mZPeak,Dual.V])
    intro P hp hw
    obtain ⟨hn,he,_,_,site⟩ := ok P hp hw
    exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),site⟩
  apply ss.tightBase s.located.lower (F:=mZPeak)
  apply baseProjection.source_tight (M:=id) (ax:=active) thin hy ss.weights ss.scale hc ss.inside _ _ _ _ _ hz
    free
  · intro P hp
    by_cases hw : weights P = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ok P hp hw
    rw [he,reg.jet P hp hn]
    exact baseProjection.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp
    exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : weights P = 0
    · rw [hw,mul_zero]
      exact reg.samples P hp
    exact (ok P hp hw).2.2.2.1
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ok P hp hw
  exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hs,(reg.start P hp hn).1⟩

theorem allocatePeak {tab : Layers (value 11431922)}
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15480/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1031 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
    (handle : ∀ P ∈ sponsors N C i (keepOnly N C i Γ cut) cut, P ≠ ⊥ →
      let a := postedRow N C i billPeak (keepOnly N C i Γ cut) cut P
      OpenGroup (Peak.venue i).panel a → ChoiceAt (Peak.venue i) P a) :
    Nonempty (PeakAllocation N C tab i Γ cut) := by
  let keepers := keepOnly N C i Γ cut
  let b := (Peak.venue i).panel
  let pool := sponsors N C i keepers cut
  let r := postedRow N C i billPeak keepers cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w₀ Γ keepers cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have pay := Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have tb := Peak.all_terms i s.located.row
  have pe := Peak.all_ready i s.located.row
  have stop : b.stop = i.stop := pe.stop
  have each (P : Ideal R) : ∃ v z, P ∈ pool →
      ValueAt (Peak.venue i) P (registerRow N C i (15480/1000) keepers cut (fun _ => v) P) z := by
    by_cases hp : P ∈ pool
    · have meas : Measured b (r P) := q.measured (D:=billPeak) s hn stop pe.high hp pay
      have real : (r P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,stop] at h
        exact (lt_irrefl _ h).elim
      have side : val b.sheet.law.tax.s ≤ Lines.V*(15480/1000) := tb.frame.2.2.1
      obtain ⟨v,z,hv,hz⟩ := meas.choosePeak (c:=Peak.venue i) (P:=P) tb.ok
        (fun h => q.control (D:=billPeak) s hp (real h) side)
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨v,z,fun _ => ?_⟩
      have eq : registerRow N C i (15480/1000) keepers cut (fun _ => v) P =
          WithGrade (r P) v := by
        by_cases he : P = ⊥
        · simp [WithGrade,r,postedRow,registerRow,he,hv he]
        simp only [WithGrade,r,postedRow,registerRow,ite_eq_right he]
      rw [eq]
      exact hz
    exact ⟨.base,0,fun h => (hp h).elim⟩
  choose pick weights spec using each
  have got (P) (hp : P ∈ pool) : ValueAt (Peak.venue i) P
      (registerRow N C i (15480/1000) keepers cut pick P) (weights P) := spec P hp
  have reg := q.register (15480/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgPeak,Settlement.scale])
    (15480/1000) pick
  exact ⟨⟨keepers,rfl,pick,weights,⟨fun P hp => (got P hp).grade.1,fun P hp => (got P hp).grade.2⟩,
    fun P hp => (got P hp).site,
    accumulated s reg inv (fun P hp => (got P hp).extra),
    fun P hp => (got P hp).bounded,fun P hp => (got P hp).route⟩⟩

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def PeakGroups : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11431922)} {i j : Bin},
    Selection N (c*15480) (c*1000) (15480/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → ChoiceAt (Peak.venue i) P a



theorem peak_of_groups (f : PeakGroups) : PeakAllocated := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  exact allocatePeak chosen s safe u (by omega) hu hn (f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen)
end Atlas71.Physical.Mixed.Numeric
end
end
