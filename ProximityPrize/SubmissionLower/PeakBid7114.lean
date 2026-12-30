import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakSorted7114
set_option Elab.async false
set_option linter.all false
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
