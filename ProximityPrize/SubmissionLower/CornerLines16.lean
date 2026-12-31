import ProximityPrize.SubmissionLower.CornerRedeem16
import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.FullRebate
import ProximityPrize.SubmissionLower.PeakPrices7114
import ProximityPrize.SubmissionLower.PeakParent7114
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RevisedClosing

section PackCornerFence16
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

def cornerSupplement (a : Price) (k l u upper : ℕ) : Price :=
  let fee := if k=9 then 417619641 else 265*unit
  let sz := max (portion unit fee) (portion a.q (upper*500000))
  let b := max a.direct (u+times (l/2) sz)
  {a with direct := b, h := if k=9 then 0 else b, fee := fee}

theorem cornerSupplement_ok (f : Curve p w e k l u cap top q) (c : Component p w e)
    (ht : top = if k=9 then 417619641 else 265*unit) :
    (cornerSupplement (p.direct w k l u cap top q) k l u p.hi).Covers e := by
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
  unfold cornerSupplement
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

theorem cornerCurveCover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) : (m.price x k v y).Covers e := by
  by_cases hw : k ≤ 11
  · have hx : ¬k ≤ 3 := by omega
    have hy : ¬k < 9 := by omega
    simp only [Evaluated,if_neg hx,if_neg hy,numbers,if_pos hw] at h
    unfold Program.price
    simp only [if_pos (And.intro hk hw),Sheet.ticket,if_neg hx,if_neg hy,Tariff.curvePrice,if_pos hw]
    exact cornerSupplement_ok h c rfl
  simp only [Program.price,if_neg (show ¬(9 ≤ k ∧ k ≤ 11) by omega)]
  exact h.covers c

def CornerUses (k : ℕ) := k=10 ∨ 12 ≤ k
instance (k : ℕ) : Decidable (CornerUses k) := by unfold CornerUses;infer_instance

def cornerOrdinaryGrade (k : ℕ) (e : Entry) : Entry :=
  {e with family := if k = 10 then .front else e.family}

theorem cornerOrdinaryGrade.other (h : k ≠ 10) : cornerOrdinaryGrade k e = e := by
  simp [cornerOrdinaryGrade,h]

private theorem corner_cover_front {a₀ : Price} (a : a₀.Covers e) (hh : e.h = e.H) :
    (Program.ordinaryPrice 10 a₀).Covers (cornerOrdinaryGrade 10 e) := by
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

theorem cornerOrdinaryCover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    (Program.ordinaryPrice k (m.price x k v y)).Covers (cornerOrdinaryGrade k e) := by
  have a := cornerCurveCover (m:=m) hk h c
  by_cases he : k = 10
  · subst k
    simp only [Evaluated,if_neg (show ¬10 ≤ 3 by decide),if_neg (show ¬10 < 9 by decide)] at h
    have hh : e.h = e.H := (h.front (by decide)).1
    exact corner_cover_front a hh
  rw [cornerOrdinaryGrade.other he,Program.ordinaryPrice,if_neg he]
  exact a

theorem cornerCurveBid (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.bid x k v y) (cornerOrdinaryGrade k e) (if CornerUses k then e.G else 0) := by
  have a := (cornerCurveCover (m:=m) hk h c).applies c.pay
  have aa := (cornerOrdinaryCover (m:=m) hk h c).applies c.pay
  simp only [Program.bid,if_neg (show ¬(3 < k ∧ k < 9) by omega),CornerUses]
  split
  · next hu =>
      have hb : value (m.price x k v y).g * e.N ≤ e.g := (cornerCurveCover (m:=m) hk h c).base
      simp only [Evaluated,if_neg (show ¬k ≤ 3 by omega),if_neg (show ¬k < 9 by omega)] at h
      exact apply_extended aa (hb.trans_eq (h.jet (by omega)).1) h.g
  next hu =>
    rw [cornerOrdinaryGrade.other (show k ≠ 10 by omega)]
    exact apply_extended a (by simp [value,rat]) (by simp [value,rat])

theorem cornerAxisBid (hk : 3 < k) (hu : k < 9) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.bid x k v y) e e.G := by
  have a := (h.covers c).applies c.pay
  simp only [Program.bid,Program.price,if_pos (And.intro hk hu),if_neg (show ¬(9 ≤ k ∧ k ≤ 11) by omega)]
  simp only [Evaluated,if_neg (not_le.mpr hk),if_pos hu] at h
  simp only [Sheet.ticket,if_neg (not_le.mpr hk),if_pos hu] at a ⊢
  exact apply_extended a (maximum c.points h.base ((c.share h.debit _).trans h.degree)) h.degree

def cornerPanelOf (c : Concert) : QuotePanel := ⟨c.core.sheet,c.stop,c.scripts⟩

structure CornerLayout (c : Concert) : Prop where
  forest : c.core.sheet.book = boundsCorner
  flags : c.core.flags = flagsCorner
  direct : c.core.screened = false
  index : c.scripts.all (fun s => decide (3 < s.kind → s.kind < 9 → s.first = Corner16.rootOf s.kind)) = true

variable {c : Concert}

theorem cornerMinorPeak {s : Script} {Q : ℕ → Prop} (hs : s ∈ c.scripts) (hd : s.kind ≤ 3)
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

theorem cornerMinor (h : Observed (cornerPanelOf c) e) (a : (cornerPanelOf c).well = true)
    (hk : k ∈ kinds) (hu : k ≤ 3) (f : FixedCase (cornerPanelOf c).sheet.law e k) : Classified c e 0 := by
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hk
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine cornerMinorPeak (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ v => h.component v
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  exact h.fixed a hw f

theorem cornerSmall (h : Observed (cornerPanelOf c) e) (a : (cornerPanelOf c).well = true)
    (f : Small (cornerPanelOf c).sheet.law.phase e) : Classified c e 0 := by
  cases f with
  | front hf he => exact cornerMinor h (k:=1) a (by decide) (by decide) ⟨fun _ => he,by simp,by simp⟩
  | back hf he => exact cornerMinor h (k:=2) a (by decide) (by decide) ⟨by simp,fun _ => he,by simp⟩
  | proper hf he => exact cornerMinor h (k:=3) a (by decide) (by decide) ⟨by simp,by simp,fun _ _ => ⟨hf,he⟩⟩

theorem cornerCurve {s : Script} {P : ℕ → Prop} (hs : s ∈ c.scripts) (hk : 9 ≤ s.kind)
    (f : Assessment c.core.sheet s e P) : Classified c (cornerOrdinaryGrade s.kind e) (if CornerUses s.kind then e.G else 0) := by
  have old {x : Part} (hx : x.Holds c.core.sheet s.kind P (cornerOrdinaryGrade s.kind e)) :
      x.Holds c.core.sheet s.kind P e :=
    ⟨hx.order,hx.stop,hx.before,hx.after,hx.path,hx.near,hx.far⟩
  refine Or.inr ⟨s,hs,P,⟨f.split,fun x hx => f.cap x (old hx),?_,?_⟩,
    ⟨f.start.order,f.start.stop,f.start.before,f.start.after,f.start.path,f.start.near,f.start.far⟩⟩
  · intro x hx
    simp [Program.vacant,f.route.occupied (old hx),not_lt.mpr hk]
  exact fun x v y hx hl => cornerCurveBid (m:=c.core) hk (f.rate x v y (old hx) hl) (f.component x (old hx))

theorem cornerProfile (h : Observed (cornerPanelOf c) e) (a : (cornerPanelOf c).well = true)
    (u : Profile (cornerPanelOf c).sheet.law e k) : Classified c (cornerOrdinaryGrade k e) (if CornerUses k then e.G else 0) := by
  have hk := u.first
  have hl := u.last
  have hmem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hmem
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine cornerCurve (e:=e) (P:=fun _ => True) hs hk ⟨?_,?_,?_,?_,?_,?_⟩
  · have hc := (h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
    have hh : e.G ≤ val (2*((cornerPanelOf c).sheet.row (cornerPanelOf c).sheet.n).C) := by
      rw [val_scale];norm_num;linarith only [hc,h.low]
    exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun _ => u.minDegree,fun _ => hh⟩
  · intro i _ h';omega
  · exact fun _ v _ => u.cap (h.window v) h.low
  · intro t _ _ ht;omega
  · exact fun _ v => h.component v
  exact fun _ _ _ hw he => h.direct a u hw he

def AlongCorner (x i : ℕ) : Prop := Path boundsCorner x i ∧ i < 9920

theorem AlongCorner.next {x i : ℕ} (h : AlongCorner x i) (hl : (boundsCorner i).l ≠ 0) :
    AlongCorner x (boundsCorner i).l ∨ AlongCorner x (boundsCorner i).r := by
  have branches := (of_decide_eq_true (allN_eq.mp Corner16.sortedPeak i h.2)).2 hl
  exact (h.1.split hl).imp (fun a => ⟨a,branches.1.1⟩) (fun a => ⟨a,branches.2.1⟩)

structure CornerAlerts (c : Concert) (e : Entry) (tag : ℕ) : Prop where
  third : (flagsCorner tag).testBit 1 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.J ≤ val (c.core.sheet.row j).J
  second : (flagsCorner tag).testBit 2 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.H ≤ val (c.core.sheet.row j).J
  pair : (flagsCorner tag).testBit 3 = true → c.core.screened = true → val 900001 < e.t

theorem cornerAxis {tag : ℕ} (h : Observed (cornerPanelOf c) e) (ha : (cornerPanelOf c).well = true)
    (cfg : CornerLayout c) (hk : 4 ≤ k) (ht : k ≤ 7)
    (route : Path boundsCorner tag (Corner16.rootOf k))
    (u : PricedAxis c.core.sheet.law (boundsCorner tag) e)
    (alert : CornerAlerts c e tag) : Classified c e e.G := by
  have mem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hm,rfl⟩ := QuotePanel.script ha mem
  have hf : s.first = Corner16.rootOf s.kind := (of_decide_eq_true
    (List.all_eq_true.mp cfg.index s hm)) hk (by omega)
  obtain ⟨h₀,ht',_,hc⟩ := QuotePanel.setup ha
  have beginPath : AlongCorner tag s.first := by rw [hf];exact ⟨route,by unfold Corner16.rootOf;split_ifs <;> decide⟩
  have hb (i : ℕ) (hi : AlongCorner tag i) :
      (c.core.sheet.book i).ready ∧ PricedAxis c.core.sheet.law (c.core.sheet.book i) e := by
    obtain ⟨hr,hv,_⟩ := Corner16.child hi.1 hi.2
    rw [cfg.forest]
    exact ⟨hr,u.parent h.count hv⟩
  refine Or.inr ⟨s,hm,AlongCorner tag,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i _ _ hi
    rw [cfg.forest]
    exact hi.next
  · intro t _ ht'';omega
  · intro t ht''
    have hw := h.window ht''
    have he := (hb _ ht''.path).2
    have hp := he.possible hw
    have sub := (Corner16.child ht''.path.1 ht''.path.2).2.2
    have hj (hf : (flagsCorner t.tag).testBit 1 = true) :
        (c.core.sheet.book t.tag).J ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.other.trans (alert.third (sub.back hf) t.j ht''.stop ht''.after))
    have hh (hf : (flagsCorner t.tag).testBit 2 = true) :
        (c.core.sheet.book t.tag).H ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.height.trans (alert.second (sub.front hf) t.j ht''.stop ht''.after))
    have hp' (hf : (flagsCorner t.tag).testBit 3 = true) (ha : c.core.screened = true) :
        900001 < (c.core.sheet.window t).time :=
      lt_of_not_ge fun h₀ => (alert.pair (sub.pair hf) ha).not_ge (hw.right.trans (val_le.mpr h₀))
    simp only [Program.vacant,Sheet.vacant,if_neg (show ¬s.kind ≤ 3 by omega),if_pos (show s.kind < 9 by omega),
      hp,Bool.not_true,cfg.flags,Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_false_iff_not]
    <;> simp_all only [Bool.false_eq_true,not_false_eq_true,true_and,not_lt,not_le]
    <;> aesop
  · intro t v y hv hl
    refine cornerAxisBid (m:=c.core) (by omega) (by omega) ?_ (h.component hv)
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
      h.stop.trans (congrArg val ht').ge,beginPath,fun l => by omega,fun l => by omega⟩
end Iris71.Certificate.Corridor.Auction.Peak
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a k : ℕ} {N : ℚ}

theorem cornerRemote (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) (hc : x=6 → y=6 → k ≤ 60 → N ≤ val (Port.Peak.cornerRate k)) :
    CoveredPeak x y a k N := by
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht18 : x+2*y ≤ 18
  · have eq₁ : x = 6 := by omega
    have eq₂ : y = 6 := by omega
    subst x; subst y
    by_cases h12 : k ≤ 12
    · have rate : N ≤ val 16332291022 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Peak.cornerRate,if_pos h12] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner0
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 1 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand0] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h24 : k ≤ 24
    · have rate : N ≤ val 19975565569 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Peak.cornerRate,if_neg h12,if_pos h24] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner1
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 13 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand1] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h32 : k ≤ 32
    · have rate : N ≤ val 21807645304 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Peak.cornerRate,if_neg h12,if_neg h24,if_pos h32] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner2
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 25 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand2] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h46 : k ≤ 46
    · have rate : N ≤ val 22601100329 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Peak.cornerRate,if_neg h12,if_neg h24,if_neg h32,if_pos h46] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner3
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 33 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand3] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h60 : k ≤ 60
    · have rate : N ≤ val 24893849058 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Peak.cornerRate,if_neg h12,if_neg h24,if_neg h32,if_neg h46,if_pos h60] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner4
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 47 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand4] at open'; simp [OpenFlags,open'] <;> omega
    have rate : N ≤ val 26500000000 := hn.trans (by norm_num [val,rat,unit])
    obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner5
    obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
    have open' := of_decide_eq_true hf'
    have b := (test.sound ok).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) b.cls (le_refl _) ha (show 61 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
    simp [visible,cornerBand5] at open'; simp [OpenFlags,open'] <;> omega
  by_cases ht19 : x+2*y ≤ 19
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge19
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band19,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(17:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band19] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht20 : x+2*y ≤ 20
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge20
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band20,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(18:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 18 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 21*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(21*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band20] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht21 : x+2*y ≤ 21
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge21
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band21,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(19:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 19 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 22*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(22*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band21] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht22 : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge22
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band22,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(20:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 20 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 23*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(23*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band22] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht23 : x+2*y ≤ 23
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge23
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band23,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(21:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 21 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band23] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht24 : x+2*y ≤ 24
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge24
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band24,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(22:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 22 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 25*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(25*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band24] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht25 : x+2*y ≤ 25
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge25
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band25,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(23:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 23 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 26*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(26*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band25] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht26 : x+2*y ≤ 26
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge26
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band26,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(24:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 24 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 27*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(27*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band26] at hf₀; simp [OpenFlags,hf₀]
  obtain ⟨i,hp,hc⟩ := traverse_ok outside
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [outsideRow,val,rat,unit])) (.inl hh),?_⟩
  · change Plane.fee θ (↑(25:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
    rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show numeratorF 25 1 ≤ numeratorF x y by unfold numeratorF; omega)
  simp [visible,outsideRow] at hf₀; simp [OpenFlags,hf₀]

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo.Ruling Iris71.Geo.Flow
variable {P : Ideal R} {F : R} {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

theorem cornerToForest {j : ℕ} (hj : j < desk0.book.size)
    (st : Port.Peak.Located g w t h) (hi : h ≤ 1208) (hs : 0 ≤ m)
    (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (Port.Peak.offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₅₁ : planeX F = 5 → planeY F = 1 → planeA F ≤ 900 → planeB F ≤ 2 → Γ.card ≤ 60000000000000000)
    (q₄ : planeX F = 4 → planeY F = 1 → Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) → Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N := by
  have paid := Port.Peak.price hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  apply transport hj cov
  intro r hr he
  exact Port.Peak.cap_price hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₅₁ q₄ q₄₂ q₅₂ (he.symm ▸ paid)
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Bin} {p : QuotePanel} {P : Ideal R} {F : R} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t : Finset K} {e : Entry} {c : Children N C i j} {a : Bounds} {J : Ideal R}

theorem Batch.cornerPanel (u : Batch c g w t E e) (s : Selection N G C E L f (cb0::cornerLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (he : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (hj : J ∈ u.nodes) (hd : c.dim J = 1) (ht : value 900000 < e.t) :
    Panel72 J p.sheet.law.phase g w (u.fibre J) := by
  have h₀ := c.valid J (u.some hj)
  rw [hd] at h₀
  have hp : Surface J := (h₀.resolve_left (by simp)).2
  have hz := u.time J hj
  obtain ⟨hH,hn⟩ := Sheets.sizes s c (u.some hj) hd hp he frame.slope ht hz
  have cart := Sheets.cartesian s c (u.some hj) hd hp he hM ht hz pk tune frame (u.subset J hj) (u.onCurve J hj)
  refine ⟨hp.prime,hp.size,hp.seeds,hH,hn,u.onCurve J hj,⟨t,h,pk,tune,u.subset J hj⟩,frame.bound,?_⟩
  apply cart.1.mono
  rw [show Dual.val 101000000 = 101/100 by norm_num [Dual.val,rat,Dual.unit]]
  exact cartesian_size72 frame.slope ht

theorem Batch.payCorner (u : Batch c g w t E e) (s : Selection N G C E L f (cb0::cornerLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (ht : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w t N C i j E p)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay srv he
  intro J hj hd r hr m hm hm' z hz
  have π := u.cornerPanel s frame tune pk ht hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  have cart := Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'
end Iris71.Certificate.Corridor.Auction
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
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Atlas71.Last Settlement Auction
open Iris71.Certificate.Interval Iris71.Dual Iris71.Geo.Radial Live72
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M f h d : ℕ} {E z : ℚ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {t Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
variable {P : Ideal R} {F : R} {H : Raw} {r R₀ : Entry} {v : Family} {c : Peak.Concert}
variable {p b : QuotePanel} {D : Interval.Terms E}

theorem corner_gates : Gates72 billCorner := ⟨rfl,rfl⟩
theorem corner_gates0 : Gates72 billCorner0 := ⟨rfl,rfl⟩

theorem corner_book {m : Peak.Manifest} {g0 : Trail} {sh : Auction.Sheet}
    (ok : Peak.StampedCorner m g0 i sh) (hi : i.check = true) :
    TickBook 11360328 i sh billCorner0 strongCorner m.widths := by
  have hz : dJCorner.Valid (backMotion strongCorner.h) 100000000
      (secondProjection.lens.cutoff (backMotion strongCorner.h)) := by
    have eq : backMotion strongCorner.h = mJCorner := rfl
    rw [eq]
    have hc : secondProjection.lens.cutoff mJCorner = 109/100 := by
      norm_num [Lens.cutoff,Projection.lens,topRate,mJCorner]
    rw [hc]
    exact okJCorner
  refine ⟨by norm_num [strongCorner, mGCorner, topRate],by norm_num [strongCorner, mHCorner, halfTop],rfl,rfl,rfl,rfl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongCorner.gv ok.strong,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongCorner.hv ok.high,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billCorner0.gv ok.base0,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billCorner0.hv ok.front,?_⟩
  intro tab pool w' t' hx source n hn
  exact ok.boundary hx source (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))

def CornerFifthUse (P : Ideal R) (r : Entry) (z : ℚ) :=
  z ≠ 0 → P ≠ ⊥ ∧ z = r.G ∧ baseProjection.Screen mZCorner P ∧ mZCorner.f*z ≤ r.N ∧
    Weak.ZSite baseProjection mZCorner P

structure CornerValueAt (c : Peak.Concert) (P : Ideal R) (r : Entry) (z : ℚ) : Prop where
  grade : AdmitGrade billCorner P r
  site : r.g ≠ 0 → Weak.Site baseProjection billCorner.g P
  extra : CornerFifthUse P r z
  bounded : z ≤ 2*r.H
  route : Peak.Classified c r z

def CornerChoiceAt (c : Peak.Concert) (P : Ideal R) (r : Entry) :=
  ∃ (v : Family) (z : ℚ), (P = ⊥ → v = .base) ∧ CornerValueAt c P (WithGrade r v) z

theorem Measured.minorCorner (h : Measured (Peak.cornerPanelOf c) r) (a : (Peak.cornerPanelOf c).well = true)
    (side : val (Peak.cornerPanelOf c).sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    Peak.Classified c r 0 := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Peak.cornerMinorPeak (c:=c) (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=(Peak.cornerPanelOf c).sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega

theorem Measured.chooseCorner (h : Measured (Peak.cornerPanelOf c) r) (a : (Peak.cornerPanelOf c).well = true)
    (side : r.t < val c.stop → val c.core.sheet.law.tax.s * r.Q ≤ r.H)
    (handle : OpenGroup (Peak.cornerPanelOf c) r → CornerChoiceAt c P r) : CornerChoiceAt c P r := by
  let b := Peak.cornerPanelOf c
  have base (hk : Peak.Classified c (WithGrade r .base) 0) : CornerChoiceAt c P r := by
    refine ⟨.base,0,fun _ => rfl,?_,fun h => (h rfl).elim,?_,?_,hk⟩
    · simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
    · exact fun h₀ => (h₀ rfl).elim
    exact mul_nonneg (by norm_num) h.height
  have free (hh : val b.free.q*r.N ≤ r.Q) : CornerChoiceAt c P r := by
    have hv : r.N ≤ Dual.val (265*Dual.unit) := by rw [val_whole];norm_num;exact h.ceiling
    have hz : val 0*r.N=0 := by simp
    have hh' : val 0*r.N ≤ val 0 := hz.le.trans val_zero.ge
    have ok : b.free.Covers (WithGrade r .base) :=
      ⟨h.count,h.stop,hh,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
       val_zero.le,val_zero.le,hv,hh',hh'⟩
    apply base; left
    exact Peak.apply_extended (ok.applies h.pay) (by simp [value,rat]) (by simp [value,rat])
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact free cost
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine free ?_; simp only [QuotePanel.free]; exact hv
  have hm (v : Family) : Measured (Peak.cornerPanelOf c) (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact base ((hm .base).minorCorner (c:=c) a (side he) (kind:=1) (.inl rfl) (fun _ => hf) (by intro;omega))
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact base ((hm .base).minorCorner (c:=c) a (side he) (kind:=2) (.inr rfl) (by intro;omega) (fun _ => hb))
  exact handle ⟨cost,he,hf,hb⟩

theorem accumulatedCorner {pool : Finset (Ideal R)} {active : Ideal R → Bool} {row : Ideal R → Entry}
    {weights : Ideal R → ℚ} {tab : Layers (value 11360328)}
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (reg : Register N C (14974/1000) i pool active row)
    (inv : Lens.Invoices mgCorner pool id (fun P => (row P).N))
    (ok : ∀ P ∈ pool, CornerFifthUse P (row P) (weights P)) :
    Peak.FifthCorner tab i pool row weights := by
  have ss := s.survey
  have thin := Lens.flight_thin
  have hy : baseProjection.coeff * 3 ≤ mZCorner.Y := by norm_num [baseProjection,mZCorner]
  have hc : baseProjection.Compatible mZCorner (14974/1000) := by
    constructor <;> norm_num [baseProjection,mZCorner,topRate,Dual.V]
  have hz : Lens.Invoices mZCorner pool id (fun P => (row P).N) := inv
  have free : baseProjection.Rebates mZCorner pool id weights := by
    apply Weak.rebates_z (ax:=active)
      (by norm_num [mZCorner,topRate]) (by norm_num [mZCorner]) (by norm_num [mZCorner,Dual.V])
    intro P hp hw
    obtain ⟨hn,he,_,_,site⟩ := ok P hp hw
    exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),site⟩
  apply ss.tightBase s.located.lower (F:=mZCorner)
  apply baseProjection.source_tight (M:=id) (ax:=active) thin hy ss.weights ss.scale hc ss.inside _ _ _ _ _ hz free
  · intro P hp
    by_cases hw : weights P = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ok P hp hw
    rw [he,reg.jet P hp hn]
    exact baseProjection.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp; exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : weights P = 0
    · rw [hw,mul_zero]; exact reg.samples P hp
    exact (ok P hp hw).2.2.2.1
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ok P hp hw
  exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hs,(reg.start P hp hn).1⟩

theorem admitCorner (hv : Admissible72 v P) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) : AdmitGrade billCorner P (WithGrade R₀ v) := by
  have hf := o.2.2.1
  norm_num [Dual.val,Dual.unit,rat] at hf
  obtain ⟨hg,hh⟩ := hv.directions corner_gates
  constructor
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        change 3/100*R₀.G ≤ R₀.N
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      change 303/10000*R₀.H ≤ R₀.N
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

theorem fifthScreenCorner (hv : Admissible72 v P) (h : v.useG = true) :
    baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions corner_gates).1 h
  exact ⟨⟨F,d,p,le_trans (show mZCorner.Y ≤ billCorner.g.Y by norm_num [mZCorner,billCorner,mgCorner]) y⟩,
    Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZCorner.gain*mZCorner.Y ≤ billCorner.g.Y by
      norm_num [mZCorner,billCorner,mgCorner]) y⟩⟩

theorem baseSiteCorner (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billCorner.g P)
    (hr : (WithGrade R₀ v).g ≠ 0) : Weak.Site baseProjection billCorner.g P := by
  have h : v.useG = true := by
    by_contra hn; exact hr (by simp [WithGrade,Entry.g,hn])
  cases v with
  | full =>
    change Iris71.Geo.Classified .full P at hv
    rcases hv with h|⟨F,d,p,hy⟩
    · contradiction
    exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billCorner.g.gain*billCorner.g.Y ≤ topRate by
      norm_num [billCorner,mgCorner,topRate]) hy⟩
  | weak => exact hg rfl
  | _ => contradiction

theorem chooseRawCorner (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (ha : AdmitGrade billCorner P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : CornerChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1; norm_num [Dual.val,Dual.unit,rat] at hf; linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz]; exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFromCorner (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : CornerChoiceAt c P R₀ :=
  chooseRawCorner hp o h (admitCorner hv o h) (baseSiteCorner hv hg) values u

def ordinaryPanelCorner (c : Peak.Concert) : QuotePanel :=
  {Peak.cornerPanelOf c with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCaseCorner (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P) (ok : (Peak.cornerPanelOf c).well = true)
    (obs : Observed (Peak.cornerPanelOf c) (WithGrade R₀ v))
    (it : Item (ordinaryPanelCorner c) (WithGrade R₀ v)) :
    CornerChoiceAt c P R₀ := by
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he; subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFromCorner hp o h hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.cornerSmall obs ok hs)
  | @curve k hk =>
    have route := Peak.cornerProfile obs ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billCorner P (WithGrade R₀ .front) := ⟨fun h => (h rfl).elim,(admitCorner hv o h).2⟩
      change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
      exact chooseRawCorner hp o h hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreenCorner hv rfl⟩) route
    rw [Peak.cornerOrdinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']; simp [face,he]; split_ifs <;> simp
    apply chooseFromCorner hp o h hv (fun h => (hn h).elim) _ route
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreenCorner hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]; unfold Peak.CornerUses at hu; unfold face; split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
      have hn : R₀.N ≤ Dual.val 0 := charge.limit
      have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
      exact (hp.not_ge (hn.trans val_zero.le)).elim

theorem fullObservationCorner {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured (Peak.cornerPanelOf c) u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 (Peak.cornerPanelOf c) P u) (hv : Eligible72 v P) :
    Observed (Peak.cornerPanelOf c) (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem Regular.cornerItem (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j) (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w Γ h) (limit : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w Γ N C i j E p) (cz : CornerLimits M D)
    (boundJ : (postedRow N C i D Δ cut P).J ≤ 1460)
    (a : ParentCase p (WithGrade (postedRow N C i D Δ cut P) v) P) :
    Item p (WithGrade (postedRow N C i D Δ cut P) v) := by
  cases a with
  | small hs => exact .small hs
  | axis hk hu route bound => exact .axis hk hu route bound
  | @curve k b =>
    let e := WithGrade (postedRow N C i D Δ cut P) v
    let B := (q.batch (D:=D) s hp).graded v
    have ep : 0 < e.G := (Dual.val_pos (by decide : 0 < 15000000)).trans_le b.minDegree
    have he := s.survey.scale.large
    have par := (q.sponsor hp hn).1
    rw [b.ordinary] at par
    have hdeg : degreeG P = e.G := by
      simp [e,WithGrade,postedRow,registerRow,hn,b.ordinary,multiplier]
    have hs : Screen B p := ⟨srv,frame,
      fun J hj hd => B.cornerPanel s frame tune pk limit hM hj hd,ep,by
        simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        exact first_half P _ he par⟩
    have hv : Incident B N G C M P L := by
      refine ⟨s.survey,par,ep,hdeg,?_,?_⟩
      · intro J hj
        exact ((mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
      intro r hr
      have hlo : value 215000 < closeTime i N C P :=
        (show value 215000 < value 900000 by norm_num [value,rat]).trans hr.1
      have ht : r ≤ closeTime i N C P - value 215000 := hr.2.2
      rw [closeTime,if_neg hn] at hlo ht
      rcases lt_max_iff.mp hlo with u|u
      · exact (lt_irrefl _ u).elim
      rw [max_eq_right u.le] at ht
      linarith only [ht]
    have hw : Widths P e := by
      refine ⟨b.view,?_,?_,(boundJ.trans (by norm_num))⟩
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeI P ≤ 4*Lines.B*(1*(degreeG P/2 + degreeI P/(4*Lines.B)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.B ≠ 0 by norm_num [Lines.B])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.B])
          (div_nonneg (degreeG_nn par) (by norm_num)))
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeJ P ≤ 4*Lines.A*(1*(degreeG P/2 + degreeJ P/(4*Lines.A)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.A ≠ 0 by norm_num [Lines.A])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.A])
          (div_nonneg (degreeG_nn par) (by norm_num)))
    apply Item.curve (b.profile hv hs hw _)
    simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
    exact second_half P _ he par

theorem Regular.allowanceCorner (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    let y := postedRow N C i D Δ cut P
    y.N*Settlement.scale+586300000000*y.H+41700000000*y.J ≤ (fiber Δ (home N C i cut) P).card := by
  let y := postedRow N C i D Δ cut P
  have ha : 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A := by
    apply sum_nonneg
    intro A hA
    have hc := q.kid (mem_filter.mp hA).1
    unfold adjustment
    split
    · exact surfaceLoss_nn hc.2.2.1
    next hn =>
      have hd := (hc.2.2.2.resolve_right (fun h => hn h.1)).2.size
      have h₁ : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
      have h₂ := lineN_nn hd.le
      have h₃ := lineH_nn hd.le
      have h₄ : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        have h₅ := (seated N C i A).low q.time hc.1 hc.2.2.1
        norm_num [timeL,lastAt,value,rat] at h₅ ⊢; linarith only [h₅]
      unfold lineError; positivity
  have hb : 0 ≤ y.H := by
    simp only [y,postedRow,registerRow,ite_eq_right hn]
    exact firstProjection.actual_nn s.survey.scale.large (q.sponsor hp hn).1
  have hy : 0 < y.N := (mul_nonneg (Dual.val_nn _) hb).trans_lt o.2.2.1
  have hv : reserveAt E P = 586300000000*y.H + 41700000000*y.J := by
    simp only [y,postedRow,registerRow,reserveAt,posted,ite_eq_right hn]
  have hc : 586300000000*y.H + 41700000000*y.J ≤ max 0 (chargedAt N C i E Δ cut P) :=
    hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
  dsimp only; rw [add_assoc]
  apply (add_le_add le_rfl hc).trans
  unfold y at hy; unfold postedRow registerRow at hy ⊢; simp only at hy ⊢; unfold netSamples at hy ⊢
  rw [max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
  rw [div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne',sub_add_cancel]

theorem Regular.liveCorner (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j) (d : CornerLimits M D)
    (ha : Tuned.Agreement g w t h) (hs : Span72 h) (he : 10751/1000 ≤ E)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    ((postedRow N C i D Δ cut P).H ≤ 1460 ∧ (postedRow N C i D Δ cut P).J ≤ 1460) →
    Live72 g w t (fiber Δ (home N C i cut) P) h P (postedRow N C i D Δ cut P) := by
  have p := (q.sponsor hp hn).1
  intro hl
  have h₀ := s.survey.scale.large
  have h₁ := degreeG_nn p
  have hm : 1 ≤ multiplier (isAxis P) E := by unfold multiplier;split <;> first | exact le_rfl | linarith only [he]
  have h₂ : 0 ≤ degreeI P := by
    change 0 ≤ firstProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) p.size.le) (by norm_num)
  have h₃ : 0 ≤ degreeJ P := by
    change 0 ≤ secondProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) p.size.le) (by norm_num)
  refine ⟨p,q.sponsors_on,fun z hz => q.sub (fiber_mem.mp hz).1,ha,hs,?_,q.allowanceCorner s hp hn o,?_,?_,?_,?_,?_,?_,
    hl.1,hl.2,o.2.2.1,o.2.2.2,?_⟩
  · exact (le_div_iff₀ Settlement.Frame.scale_pos).mp (netSamples_le _ _)
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact le_mul_of_one_le_left h₁ hm
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeI P ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₂ hm).trans_eq; change u*degreeI P = _; norm_num [Lines.B]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeJ P ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₃ hm).trans_eq; change u*degreeJ P = _; norm_num [Lines.A]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    intro ax
    have ht : 10751/1000 ≤ multiplier (isAxis P) E := by rw [multiplier,if_pos ax];exact he
    let u := multiplier (isAxis P) E
    refine ⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
    · change _ ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
      apply (mul_le_mul_of_nonneg_right ht h₂).trans_eq; change u*degreeI P = _; norm_num [Lines.B]; ring
    change _ ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (mul_le_mul_of_nonneg_right ht h₃).trans_eq; change u*degreeJ P = _; norm_num [Lines.A]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact first_half P _ h₀ p
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact second_half P _ h₀ p
  intro no
  simp only [postedRow,registerRow,ite_eq_right hn,no]
  refine ⟨(one_mul _).symm,?_,?_⟩
  · change degreeI P = 4*Lines.B*(1*(degreeG P/2+degreeI P/(4*Lines.B))-1*degreeG P/2); norm_num [Lines.B]; ring
  change degreeJ P = 4*Lines.A*(1*(degreeG P/2+degreeJ P/(4*Lines.A))-1*degreeG P/2); norm_num [Lines.A]; ring

theorem Live72.tinyCorner (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F) (hp : 0 < tinyFee (planeX F) (planeY F)) :
    Γ.card ≤ Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
      (2130706433*planeB F+11010+2000000*planeY F) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  have hs : Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G) := by
    change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
    rw [l.width,l.slope]; unfold Quartz72.Pressure.Tiny.Small; unfold tinyFee at hp; split at hp <;> omega
  have hc := Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  have he : Quartz72.jetDegree G = planeX F := l.width
  rw [he,l.slope] at hc; exact hc

theorem Live72.quarticCorner (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F) (hx : planeX F = 4) (hy : planeY F = 1) :
    Γ.card ≤ 392000*(2130706433*planeB F+30100) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
    (l.first.trans_le (ha.trans (by decide))) (l.second.symm ▸ hb) l.second.le l.samples

theorem Live72.budgetCorner (q : Live72 g w t Γ h P r) (tot : 264940000000000000 = t.card) :
    0 ≤ r.N ∧ r.N ≤ 265 := by
  have h₁ := (mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
  have h₂ := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
  rw [← tot] at h₂; norm_num [Settlement.scale] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩

structure CornerFence (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 10751/1000 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1200
  right : r.J ≤ 1200
  wide : 14974/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 620
  first : Iris71.Geo.Classified .front P → r.H ≤ 595
  second : Iris71.Geo.Classified .back P → r.J ≤ 595

namespace CornerFence
variable (a : CornerFence r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree; have h₁ := a.front; have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    have he := a.wide
    have hs := mul_le_mul_of_nonneg_right he h₀
    have ht := mul_le_mul_of_nonneg_right he hi
    have hu := mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,h₀]
    linarith only [hu,h₂,a.right,hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        have he := a.wide
        have hs := mul_le_mul_of_nonneg_right he h₀
        have hu := mul_le_mul_of_nonneg_right he hj
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

theorem proper {φ : Phase} (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front; norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 10751/2000*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 1171/1000*(r.H-10751/2000*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 14974/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])
  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 42 := by
      linarith only [mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 ∨ (degreeG P+1)/θ ≤ 135 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 42 := by
      rw [θ]
      rcases le_total (degreeG P) 20 with ht|ht
      · left;linarith
      exact Or.inr ⟨by linarith only [hv'],ht,hv'⟩
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
    exact .inr ⟨.inl hc,fun _ h => (room' a.wide).large b.seedB hs h⟩
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ; linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega]; norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
  exact .inr ⟨.inr hc,fun _ h => (room' a.wide).medium b.seedB hs h⟩

theorem floors (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢; linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢; linarith only [hg,hh]

theorem byProbe {k : ℕ} (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : Edge72.Pass k b) (tune : Tuning72 b.sheet.law.phase h) :
    ∃ v, Eligible72 v P ∧ Small b.sheet.law.phase (WithGrade r v) := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1.1.trans (by decide)
  have hh := q.degrees.2.2.1
  rcases a.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv',hb⟩
  · refine ⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
    intro x h; change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.sheet.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (val_nn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) : r.N ≤ b.sheet.law.phase.curveFee x*r.H :=
    (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv' with hv'|hv'
  · exact ⟨.full,⟨hv',by simp⟩,.proper (.inr rfl) (fun x _ hx => hl x hx)⟩
  exact ⟨.front,⟨hv',by simp⟩,.proper (.inl rfl) (fun x _ hx => hl x hx)⟩

omit a in
theorem endpoints (cfg : (c.core.sheet.row c.core.sheet.n).C ≤ 1200*unit ∧ (c.core.sheet.row c.core.sheet.n).G ≤ 620*unit ∧
      (c.core.sheet.row c.core.sheet.n).H ≤ 595*unit ∧ (c.core.sheet.row c.core.sheet.n).J ≤ 595*unit)
    (last : Ends72 (Peak.cornerPanelOf c))
    (o : OpenGroup (Peak.cornerPanelOf c) r) (cap : AllGrades72 (Peak.cornerPanelOf c) P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 620) ∧
      (Iris71.Geo.Classified .front P → r.H ≤ 595) ∧ (Iris71.Geo.Classified .back P → r.J ≤ 595) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg,hh,hj⟩ := cfg
  have u := cap .base trivial (by simp) _ le_rfl ht
  have cv := (val_le.mpr hc).trans (show Dual.val (1200*unit) ≤ 1200 by norm_num [Dual.val,unit,rat])
  have hv := (val_le.mpr hj).trans (show Dual.val (595*unit) ≤ 595 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans cv,u.2.2.2.2.2.2.trans cv,
    fun h => (cap .full h (by simp) _ le_rfl ht).1.trans ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat])),
    fun h => (cap .front h (by simp) _ le_rfl ht).2.1.trans hv,
    fun h => (cap .back trivial (fun _ => h) _ le_rfl ht).2.2.1.trans hv⟩
end CornerFence

theorem Live72.moreCorner (q : Live72 g w t Γ h P r) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : CornerFence r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hy : planeY F = 2) : 4 ≤ planeX F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < tinyFee (planeX F) (planeY F) := by
    rw [hy]; rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.tinyCorner p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*planeB F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [Settlement.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.floors hv p
  have hf : 2 ≤ Plane.fee θ (planeX F) (planeY F) :=
    (show (2:ℚ) ≤ planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (planeB F))
  unfold Port.height floorG at hb'
  norm_num [Plane.a,θ,Lines.B] at hb'
  unfold θ at hf'
  have hw := a.wide
  have h₂ := mul_le_mul_of_nonneg_right hw hm
  linarith only [hh,he,hb',hf',h₂,hw,hm]

theorem Live72.cornerGraphRoute {m : ℕ} (q : Live72 g w t Γ h P r)
    (f : CornerFence r P (14974/1000))
    (hl : 1070 ≤ h) (hu : h ≤ 1208) (hs : 719 ≤ m) (hm : m ≤ h)
    (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Tight5 g w t h m) (pr6 : Sextic.Catalog.Price6 g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Port.Corner16.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.moreCorner hv p v f ha' hb (by omega)
  obtain ⟨hn,ht⟩ := q.budgetCorner tot
  by_cases hbr : planeX F + 2*planeY F ≤ 18 ∧ planeY F ≤ 5
  · have st : Radial.Site (planeX F) (planeY F) (planeA F) (planeB F) :=
      ⟨by have := p.xy;unfold firstColumn;split <;> omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,cov⟩ := Port.Peak.coverage st
    have site := Port.Peak.site q.data hl hu hs hm lf
    refine Port.Corner16.cornerToForest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
      (q.unit51Bound (by omega) hu hm lf p v lt ha hb)
      (q.quarticCorner p v ha' hb) (q.pair42Bound p v ha') (q.pair52Bound p v ha') ?_
    intro _ hf
    unfold smallCost
    rw [min_eq_left (by rw [if_neg (by decide : ¬ 1004 = 1687)]; exact hb')]
    exact q.tinyCorner p v ha' hb hf
  exact Port.Corner16.cornerRemote hy p.xy ha hb ht hbr
    (Port.Peak.cornerPrice (Port.Peak.site q.data hl hu hs hm lf) hu
      q.subset q.cover p v lt ha ha' hb hn ht q.count)

theorem cornerClosed {c : Peak.Concert} (cfg : Peak.CornerLayout c) (ok : (Peak.cornerPanelOf c).well = true)
    (q : Live72 g w t Γ h P r)
    (f : CornerFence r P (14974/1000))
    (hne : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) r) (meas : Measured (Peak.cornerPanelOf c) r)
    (ctr : val c.core.sheet.law.tax.s*r.Q ≤ r.H) (caps : AllGrades72 (Peak.cornerPanelOf c) P r)
    (pay : Physical72 (Peak.cornerPanelOf c) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H)
    (chosen : Port.Corner16.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N) :
    CornerChoiceAt c P r := by
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := f.floors hv p
  have hb := (Radial.seed_positive p v f.par.light hy).2
  let fam := Radial.family (planeX F) (planeY F) (planeB F)
  have elig : Eligible72 fam P := by
    constructor
    · unfold fam Radial.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam Radial.family; split_ifs <;> simp
  have obs := fullObservationCorner meas ctr caps elig
  have fee : PricedAxis c.core.sheet.law (Peak.boundsCorner i) (WithGrade r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.paid.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : Peak.CornerAlerts c (WithGrade r fam) i := by
    constructor
    · intro h j hj ht
      exact (caps .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      exact (caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    intro _ he
    rw [cfg.direct] at he; contradiction
  have anchor : fam = .weak → Weak.Site baseProjection billCorner.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he; split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZCorner P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZCorner,weakTop])
  exact chooseFromCorner hne o meas elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,by have h := p.peak_z (by omega); norm_num [mZCorner] at *; exact h⟩,site⟩) (Peak.cornerAxis obs ok cfg hk ht path fee alert)
end Iris71.Certificate.Corridor.Section
end
end
end PackCornerFence16

section PackCornerLines16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
/- The interpolation threshold adds two to both side lengths. Use one
   unit of this slack in the vertical direction. The actual support still
   has height 1158, while the breadth and narrow alternative use 1159. -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {c s v : ℚ} {n J : ℕ}
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E}
theorem Test.shorter (h : Test c s v) (hJ : 0 < J)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    support k α β (breadth c (finrank k E) J) (J-1) = ⊤ ∨
    ∃ F : k[X][Y], Prime F ∧ aevalAeval α β F = 0 ∧
      ((F.natDegree = 0 ∧ (horizontal F : ℚ)*J ≤ s*finrank k E) ∨
        (0 < F.natDegree ∧ Narrow c v J (finrank k E) (horizontal F) F.natDegree ∧
        finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
          horizontal F*F.natDegree+horizontal F+F.natDegree)) := by
  let n := finrank k E
  let A := breadth c n J
  have hn : 0 < (n : ℚ) := Nat.cast_pos.mpr finrank_pos
  have hj : 0 < (J : ℚ) := Nat.cast_pos.mpr hJ
  obtain ⟨d,w,hd,hw,hd',hw',hsize⟩ := h.box hJ n
  obtain ⟨F,hp,hgrid,hf⟩ := prime_grid α β hsize
  have ha : (horizontal F : ℚ)*J ≤ s*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.1) hj.le).trans hd'
  rcases Nat.eq_zero_or_pos F.natDegree with hz|hz
  · exact .inr ⟨F,hp,hf,.inl ⟨hz,ha⟩⟩
  have hv : (F.natDegree : ℚ)*s ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.2)
      (show 0 ≤ s by linarith only [h.width])).trans hw'
  by_cases hcut : n+2*horizontal F*F.natDegree <
      (A+2)*F.natDegree+(J-1+2)*horizontal F
  · exact .inl (interpolation hp hf hz (by have := hgrid.2; omega)
      ((hgrid.1.trans hd).trans (Nat.le_succ _)) hgen hcut)
  have h₀ : (A+2 : ℚ)*F.natDegree+((↑(J-1 : ℕ):ℚ)+2)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by exact_mod_cast le_of_not_gt hcut
  rw [Nat.cast_sub hJ,Nat.cast_one] at h₀
  have h₁ : (A+2 : ℚ)*F.natDegree+(J : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by
    linarith only [h₀,Nat.cast_nonneg (α := ℚ) (horizontal F)]
  have hh := h.thin hn hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hv (h.cap hJ n) h₁
  have h₂ : 2*(horizontal F : ℚ)*F.natDegree < n := by
    linarith only [hh.area,mul_lt_mul_of_pos_right h.small hn]
  exact .inr ⟨F,hp,hf,.inr ⟨hz,hh,evalGrid_rank hp hz hf hgen (by exact_mod_cast h₂)⟩⟩
end Iris71.Rect
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def field : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def V : ℚ := 92151602049024/682029720077824
def gap : ℚ := 17/10000
def v : ℚ := 25063/1000000
def c : ℚ := 89/10*v
def rev (p : Tariff) (E : ℚ) := rat 200 p.hi * 4*A*V*E^2/(gap*field)
def forward (E : ℚ) := gap*scale/(4*B*V*field*E^2)
def rect (a : ℚ) := 89/10*11/1159*a
def off (a : ℚ) := c*(v+1/1159)*a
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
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
theorem Caps.loss (h : Caps a u n n' H) : (51531/5)*H ≤ 710000000*gap*u*H := by
  apply mul_le_mul_of_nonneg_right _ h.height
  unfold gap
  linarith only [h.time]
theorem Caps.main (h : Caps a u n n' H) : 0 ≤ unitFee a u*field*n :=
  mul_nonneg (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le) h.degree.le
theorem Caps.value (h : Caps a u n n' H) : (51531/5)*H ≤ bill a u n n' H := by
  unfold bill tax
  linarith only [h.main,h.loss,h.reverse,h.degree]
theorem Caps.seed (h : Caps a u n n' H) : field*3*n/1159+n' ≤ bill a u n n' H := by
  have hf : 3/1159 ≤ unitFee a u := le_trans (by norm_num [c,v]) (baseFee _ _ h.pos h.live)
  have hg := mul_le_mul_of_nonneg_right hf (mul_nonneg field_pos.le h.degree.le)
  unfold bill tax
  linarith only [hg,h.reverse,h.degree,h.loss,h.height]

theorem Caps.small (h : Caps a u n n' H) (he : field*n ≤ n') : n ≤ 1158 := by
  have hr := (mul_le_mul_of_nonneg_left he h.live.le).trans
    (h.cap.trans (mul_le_mul_of_nonneg_right h.low field_pos.le))
  have hx := mul_le_mul_of_nonneg_right h.time (mul_nonneg field_pos.le h.degree.le)
  unfold field at hr hx
  linarith only [hr,hx]

theorem Caps.rectangle (h : Caps a u n n' H) :
    89/10*(11*n*n'/1159+1158*H) ≤ bill a u n n' H := by
  have h₀ : 89/10*11*n'/1159 ≤ unitFee a u * field := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
    rw [div_mul_eq_mul_div _ u field]
    apply (le_div_iff₀ h.live).mpr
    unfold rect
    linarith only [h.cap,mul_nonneg h.pos field_pos.le]
  unfold bill tax
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1159 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    j*δ ≤ (v+1/1159)*v*n*n' + v*(1159/11)*n' + (5/2)*v*(1159/11)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ m := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : m*j+m ≤ (v+1/1159)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1159/11 := by linarith only [hn.vertical]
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
    (hn : Rect.Narrow 11 v 1159 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    89/10*j*(field*m+δ)+j ≤ bill a u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area field_pos.le
  have h₂ : off a/u*field ≥ c*(v+1/1159)*n' := by
    rw [ge_iff_le,div_mul_eq_mul_div]
    apply (le_div_iff₀ h.live).mpr
    have hx : 0 ≤ c*(v+1/1159) := by norm_num [c,v]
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
set_option maxHeartbeats 2500000
namespace Iris71.Certificate.Corridor.Auction.CornerLines
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1158 → N ≤ (51531/5)*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1159 → N ≤ (51531/5)*H
  span : let A := breadth 11 (finrank k E) 1159
    support k α β A 1158 = ⊤ → N ≤ 89/10*(A*n'+1158*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ field*horizontal F+n' ∨ n' = field*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Rect.Narrow 11 v 1159 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u a : ℚ}
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps a u (finrank k E) n' H) : N ≤ bill a u (finrank k E) n' H := by
  rcases test.shorter (by decide : (0:ℕ) < 1159) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply le_trans _ hc.rectangle
    have hh := h.span h₀
    have hl : (breadth 11 (finrank k E) 1159 : ℚ) ≤ 11*finrank k E/1159 := by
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
    have hh : (F.natDegree : ℚ) ≤ 1159 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end Iris71.Certificate.Corridor.Auction.CornerLines
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked72.rect_priceCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 11 (finrank (Generic 1) F) 1159) 1158 = ⊤) :
    let b := Rect.breadth 11 (finrank (Generic 1) F) 1159
    (Γ.card : ℚ) ≤ 89/10 * (b*lineR J+1158*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Certificate.Corridor.Auction.CornerLines.test.cap (J:=1159) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1158 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span1158 e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price72 h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {a u : ℚ}
theorem Marked72.receiptCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Certificate.Corridor.Auction.CornerLines.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_priceCorner hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    change (Γ.card:ℚ) ≤ Census.p*horizontal P+lineR J
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked72.boundCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hc : Certificate.Corridor.Auction.CornerLines.Caps a u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.CornerLines.bill a u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    obtain ⟨hsmall,hbill⟩ := hc.lift (Nat.cast_pos.mpr finrank_pos) hm
    exact ((h.receiptCorner hf hx hy hg hd hr).bound hsmall).trans hbill
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1158 := by
      rw [← hf.degree]
      exact hc.small hd
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
theorem Marked72.censusCorner (h : Marked72 J G w Γ) {a u : ℚ}
    (hc : Certificate.Corridor.Auction.CornerLines.Caps a u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.CornerLines.bill a u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.boundCorner hf hc (h.relation hf)
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {E : ℚ}
variable {M G C f : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ r : ℚ}
namespace CornerLines
def due (P : Projection) (E τ : ℚ) (J : Ideal R) :=
  P.payment E (value 170000) τ J 0
def charge (J : Ideal R) (τ : ℚ) := tax (τ+gap) (lineN J) (lineR J) (lineH J)
def adjusted (J : Ideal R) (τ : ℚ) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem value_eq : value 170000 = gap := by norm_num [value,rat,gap]
theorem regular (hr : Ready p.sheet.law E) (hp : Packet72 g w t h)
    (lo : 1004 ≤ h) (hi : h ≤ 5526) (hg : Γ ⊆ t)
    (hl : Line J) (hon : On g w J Γ) (ht : value 900000 ≤ τ+value 215000)
    (hf : due firstProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hb : due secondProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hr₀ : 0 < r) (hr₁ : r ≤ τ) :
    p.sheet.law.limit r * adjusted J τ Γ ≤ due firstProjection E τ J := by
  have hu : 171/20000 ≤ τ+gap := by
    norm_num [value,rat] at ht
    unfold gap
    linarith only [ht]
  have hn : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hl.prime hl.size hl.seed)
  have hn' : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hl.size.le
  unfold due at hf hb ⊢
  rw [value_eq] at hf hb ⊢
  change (τ+gap)*gap*(lineN J/(4*B*V*E^2)) ≤ _ at hf
  change (τ+gap)*gap*(lineR J/(4*A*V*E^2)) ≤ _ at hb
  change _ ≤ (τ+gap)*gap*(lineN J/(4*B*V*E^2))
  obtain ⟨hs,hc⟩ := hr.financed hu hn hn' (lineH_nn hl.size.le) hf hb
  have small : lineN J < p7000 := by norm_num [p7000,field] at hs ⊢; exact hs
  have hmarked : Marked72 J g w Γ := ⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
    small,hon,t,h,hp,lo,hi,hg⟩
  have hbill := hmarked.censusCorner hc
  unfold adjusted charge
  rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (lineN J) (lineR J) (lineH J))/scale) 0 with hz|hz
  · rw [max_eq_left hz,mul_zero]
    have hh : 0 < τ+gap := hc.live
    have he := hr.1
    have hg' : 0 < gap := by norm_num [gap]
    have hd : 0 < 4*B*V*E^2 := by unfold B V; positivity
    positivity
  rw [max_eq_right hz]
  exact hr.adjust hr₀ (add_le_add_left hr₁ _) hn.le hbill

def LinePaid (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5)) (C : ℕ)
    (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop :=
  ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 0 →
    ∀ Γ ⊆ t, On g w J Γ → value 900000 ≤ c.hours J + value 215000 →
    ∀ r, 0 < r → r ≤ c.hours J →
    p.sheet.law.limit r * adjusted J (c.hours J) Γ ≤ due firstProjection E (c.hours J) J

theorem pricedList {ls : List Bin} (hp : Packet72 g w t h) (lo : 1004 ≤ h) (hi : h ≤ 5526)
    (s : Selection N G C E L f ls i j) (hh : p.sheet.law.hi = i.hi) (hr : Ready p.sheet.law E) :
    LinePaid g w t N C i j E p := by
  intro c J hj hd Γ hg hon ht r hr₀ hr₁
  have hc := c.valid J hj
  rw [hd] at hc
  have hl : Line J := (hc.resolve_right (by simp)).2
  have bound (P : Projection) (hq : c.due P E < rat 200 i.hi) :
      due P E (c.hours J) J ≤ rat 200 p.sheet.law.hi := by
    rw [hh]
    unfold due
    apply le_trans _ hq.le
    unfold Children.due
    have hnn (a) (ha : a ∈ c.nodes) :=
      P.pay_nn hr.1 (show 0 ≤ value 170000 by norm_num [value,rat]) (c.nonneg a ha) (c.valid a ha)
    have hy := single_le_sum hnn hj
    rw [hd] at hy
    exact hy
  obtain ⟨hf,hb⟩ := max_lt_iff.mp (c.bothList s)
  exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁
end CornerLines
end Iris71.Certificate.Corridor.Auction
end
end
end PackCornerLines16
