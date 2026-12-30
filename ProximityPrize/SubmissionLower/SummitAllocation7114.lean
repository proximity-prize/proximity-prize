import ProximityPrize.SubmissionLower.SummitClaim7114
import ProximityPrize.SubmissionLower.SummitCeiling7114
import ProximityPrize.SubmissionLower.SummitBid7114
import ProximityPrize.SubmissionLower.Sailing14
import ProximityPrize.SubmissionLower.SummitWeak7114
set_option Elab.async false
set_option linter.all false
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

theorem Regular.controlPeak {ls : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f ls i j)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) {price : ℚ}
    (side : price ≤ Lines.V*E) :
    price * (postedRow N C i D Δ cut P).Q ≤ (postedRow N C i D Δ cut P).H := by
  let U := mine (kids Δ cut) (seating N C i) P
  let r := closeTime i N C P-value 215000
  have he := s.survey.scale.large
  have hu := (q.sponsor hp hne).1
  have ht (a : Ideal R) (ha : a ∈ U) : q.children.hours a = r := by
    change closeTime i N C (seating N C i a)-value 215000 = _
    rw [(mem_filter.mp ha).2]
  have hval (a : Ideal R) (ha : a ∈ U) : Child a (rankKid a) :=
    q.children.valid a (mem_filter.mp ha).1
  have hz : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [closeTime,ite_eq_right hne]
    exact le_max_left ..
  have hQ : (postedRow N C i D Δ cut P).Q =
      ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) := by
    apply sum_congr rfl
    intro a ha
    change firstProjection.payment E _ (q.children.hours a) a _ = _
    rw [ht a ha]
  have hH : (postedRow N C i D Δ cut P).H = firstProjection.actual E (isAxis P) P :=
    ite_eq_right hne
  rw [hQ,hH]
  rcases U.eq_empty_or_nonempty with ho|⟨a,ha⟩
  · rw [ho,sum_empty,mul_zero]
    exact firstProjection.actual_nn he hu
  have high : value 215000 + r ≤ age N C P := by
    have hx := q.kid (mem_filter.mp ha).1
    have hh := (seated N C i a).low q.time hx.1 hx.2.2.1
    rw [(mem_filter.mp ha).2,closeTime,ite_eq_right hne] at hh
    have h : value 215000 < value 900000 := by norm_num [value,rat]
    have hv := (lt_max_iff.mp hh).resolve_left h.not_gt
    unfold r
    rw [closeTime,ite_eq_right hne,max_eq_right (h.trans hv).le,add_sub_cancel]
  have hfee := firstProjection.inside (z:=value 215000) (s:=value j.gap)
    (b:=value 170000) (r:=r) (d₀:=rankKid) (M:=id) (U₀:=U) s.survey.weights s.survey.scale
    (val_nn _) (val_nn _) hz s.survey.left.clock hu high
    (fun u h v h' => q.children.separate u (mem_filter.mp h).1 v (mem_filter.mp h').1)
    hval (fun u h => by rw [←ht u h];exact q.children.later u (mem_filter.mp h).1)
    (fun u h => by rw [← (mem_filter.mp h).2];exact (seated N C i u).cover)
  have nn : 0 ≤ ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) :=
    sum_nonneg fun t ht => firstProjection.pay_nn he (val_nn _) hz (hval t ht)
  apply le_trans (mul_le_mul_of_nonneg_right side nn)
  change Dual.V*E*_ ≤ _
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos he Dual.V_pos)).mp hfee

theorem Regular.measuredPeak {ls : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f ls i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (hp : P ∈ sponsors N C i Δ cut)
    (srv : Service g w Γ N C i j E b) :
    Measured b (postedRow N C i D Δ cut P) := by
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
  have nh : 0 ≤ (row P).G/2 := div_nonneg degree.1 (by norm_num)
  refine ⟨reg.time P hp,?_,reg.samples P hp,?_,hq P hp,?_,degree.1,nh.trans degree.2.1,
    nh.trans degree.2.2,degree.2.1,degree.2.2,(q.batchPeak (D:=D) s hp).plain srv⟩
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 264940000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.bothList s)).1.le)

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

structure PeakAllocation (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11372577))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  full : kept = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  z : Ideal R → ℚ
  dirs : ActiveDirections Interval.billPeak (sponsors N C i kept cut) (registerRow N C i (15058/1000) kept cut pick)
  sites : ∀ P ∈ sponsors N C i kept cut,
    (registerRow N C i (15058/1000) kept cut pick P).g ≠ 0 →
    Weak.Site baseProjection Interval.billPeakB.g P
  fifth : Peak.FifthB L i (sponsors N C i kept cut) (registerRow N C i (15058/1000) kept cut pick) z
  zbound : ∀ P ∈ sponsors N C i kept cut, z P ≤ 2*(registerRow N C i (15058/1000) kept cut pick P).H
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venue i)
    (registerRow N C i (15058/1000) kept cut pick P) (z P)

theorem PeakAllocation.report {tab : Layers (value 11372577)}
    (r : PeakAllocation N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15058/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11372577 15058 i j).safe (peakCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card) :
    Nonempty (PeakReport N C tab i Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub := r.full.subset
  have q : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  have inv := q.invoices u hn hh (d:=76133) (.inl ⟨by omega,rfl⟩) Interval.mgPeak
    (by norm_num [Interval.mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,Interval.mgPeak,Settlement.scale])
    (15058/1000) r.pick
  have reg := q.register (15058/1000) r.pick s.located.gap
  have sg : baseProjection.RebatesB Interval.billPeakB.g (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (15058/1000) r.kept cut r.pick P).g) := by
    apply Weak.rebates_g (ax:=isAxis)
      (by norm_num [Interval.billPeakB,Interval.mgPeakB,Interval.mgPeak,topRate])
      (by norm_num [Interval.billPeakB,Interval.mgPeakB,Interval.mgPeak,weakTop])
      (by norm_num [Interval.billPeakB,Interval.mgPeakB,Interval.mgPeak,Dual.V])
    intro P hp hw
    have hn' : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Dual.Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨reg.parent P hp hn',?_,r.sites P hp hw⟩
    unfold Dual.Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn'
    contradiction
  have rh : firstProjection.lens.RebatesB Interval.billPeakB.h (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (15058/1000) r.kept cut r.pick P).h) :=
    firstProjection.lens.rebate_freeB (by norm_num [Interval.billPeakB,Interval.mhPeakB])
  have src := reg.sourcesB s.survey s.located
    (show ScreeningB Interval.billPeakB _ _ from ⟨inv,r.dirs.base,r.dirs.projected⟩) sg rh
  have paid := q.peak_net_total s peak_limits hs.2.1 r.pick
  have debit : remain N C i Γ cut (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (15058/1000) r.kept cut r.pick P).N) := by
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
    1033 ≤ h → h ≤ 1165 → 827 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {N : Net Ω (Fin 5)} {tab : Layers (value 11372577)} {i j : Bin},
    Selection N (3*h*15058) (3*h*1000) (15058/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11372577 15058 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    (∀ {F : R}, DivisorBox.Force N (gateTime j*Atlas71.Physical.factor (3*h*1000)) (3*h*1000) F → ¬ DivisorBox.Heavy F 4 1 0 6) →
    ∀ cut, Assignment N (3*h*1000) (gateTime j) g w t cut → Nonempty (PeakAllocation N (3*h*1000) tab i t cut)

theorem peak_report (alloc : PeakAllocated) : PeakReported := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits narrow cut chosen
  obtain ⟨r⟩ := alloc u hn hl hu hs hm h5 h6 lift s safe hits narrow cut chosen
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
    Weak.ZSite baseProjection mZPeakB P

structure ValueAt (c : Concert) (P : Ideal R) (r : Entry) (z : ℚ) : Prop where
  grade : AdmitGrade billPeak P r
  site : r.g ≠ 0 → Weak.Site baseProjection billPeakB.g P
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
    refine ⟨.base,0,fun _ => rfl,?_,?_,?_,?_,hk⟩
    · simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
    · intro h₀; simp [WithGrade,Entry.g,Family.useG] at h₀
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
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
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
    {weights : Ideal R → ℚ} {tab : Layers (value 11372577)}
    (s : Selection N G C (15058/1000) tab 5135242 (bp0::peakLane) i j)
    (reg : Register N C (15058/1000) i pool active row)
    (inv : Lens.Invoices mgPeak pool id (fun P => (row P).N))
    (ok : ∀ P ∈ pool, FifthUse P (row P) (weights P)) :
    Peak.FifthB tab i pool row weights := by
  have ss := s.survey
  have thin := Lens.flight_thin
  have hy : baseProjection.coeff * 3 ≤ mZPeakB.Y := by norm_num [baseProjection,mZPeakB,mZPeak]
  have hc : baseProjection.Compatible mZPeakB.toMotion (15058/1000) := by
    constructor <;> norm_num [baseProjection,mZPeakB,mZPeak,topRate,Dual.V]
  have hz : Lens.Invoices mZPeakB.toMotion pool id (fun P => (row P).N) := inv
  have rz : baseProjection.RebatesB mZPeakB pool id weights := by
    apply Weak.rebates_z (ax:=active)
      (by norm_num [mZPeakB,mZPeak,topRate]) (by norm_num [mZPeakB,mZPeak])
      (by norm_num [mZPeakB,mZPeak,Dual.V])
    intro P hp hw
    obtain ⟨hn,he,_,_,hzs⟩ := ok P hp hw
    exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hzs⟩
  apply ss.tightBaseB s.located.lower (F:=mZPeakB)
  apply baseProjection.source_tightB (M:=id) (ax:=active) thin hy ss.weights ss.scale hc ss.inside _ _ _ _ _ hz rz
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

theorem allocatePeak {tab : Layers (value 11372577)}
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (15058/1000) tab 5135242 (bp0::peakLane) i j)
    (hs : (mkFrame 11372577 15058 i j).safe (peakCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1033 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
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
      ValueAt (Peak.venue i) P (registerRow N C i (15058/1000) keepers cut (fun _ => v) P) z := by
    by_cases hp : P ∈ pool
    · have meas : Measured b (r P) := q.measuredPeak (D:=billPeak) s hn stop pe.high hp pay
      have real : (r P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,stop] at h
        exact (lt_irrefl _ h).elim
      have side : val b.sheet.law.tax.s ≤ Lines.V*(15058/1000) := tb.frame.2.2.1
      obtain ⟨v,z,hv,hz⟩ := meas.choosePeak (c:=Peak.venue i) (P:=P) tb.ok
        (fun h => q.controlPeak (D:=billPeak) s hp (real h) side)
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨v,z,fun _ => ?_⟩
      have eq : registerRow N C i (15058/1000) keepers cut (fun _ => v) P =
          WithGrade (r P) v := by
        by_cases he : P = ⊥
        · simp [WithGrade,r,postedRow,registerRow,he,hv he]
        simp only [WithGrade,r,postedRow,registerRow,ite_eq_right he]
      rw [eq]
      exact hz
    exact ⟨.base,0,fun h => (hp h).elim⟩
  choose pick weights spec using each
  have got (P) (hp : P ∈ pool) : ValueAt (Peak.venue i) P
      (registerRow N C i (15058/1000) keepers cut pick P) (weights P) := spec P hp
  have reg := q.register (15058/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76133) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgPeak,Settlement.scale])
    (15058/1000) pick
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
    1033 ≤ h → h ≤ 1165 → 827 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {N : Net Ω (Fin 5)} {tab : Layers (value 11372577)} {i j : Bin},
    Selection N (3*h*15058) (3*h*1000) (15058/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11372577 15058 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    (∀ {F : R}, DivisorBox.Force N (gateTime j*Atlas71.Physical.factor (3*h*1000)) (3*h*1000) F → ¬ DivisorBox.Heavy F 4 1 0 6) →
    ∀ cut, Assignment N (3*h*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (3*h*1000) i (keepOnly N (3*h*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (3*h*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (3*h*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → ChoiceAt (Peak.venue i) P a

theorem peak_of_groups (f : PeakGroups) : PeakAllocated := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits narrow cut chosen
  exact allocatePeak chosen s safe u hl hu hn (f u hn hl hu hs hm h5 h6 lift s safe hits narrow cut chosen)
end Atlas71.Physical.Mixed.Numeric
end
end
