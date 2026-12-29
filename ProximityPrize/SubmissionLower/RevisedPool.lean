import ProximityPrize.SubmissionLower.RevisedDeal
set_option Elab.async false
set_option linter.all false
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

theorem Regular.measured {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
    (hn : 250220000000000000 = Γ.card) (hb : b.stop = i.stop)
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
    nh.trans degree.2.2,degree.2.1,degree.2.2,(q.batch (D:=D) s hp).plain srv⟩
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 250220000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.bothList s)).1.le)

theorem Regular.negotiate (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 250220000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (srv : Service g w Γ N C i j E b)
    (side : val b.sheet.law.tax.s ≤ Lines.V*E) (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : ∀ P ∈ sponsors N C i Δ cut, P ≠ ⊥ →
      OpenGroup b (postedRow N C i D Δ cut P) → Offer b D P (postedRow N C i D Δ cut P)) :
    ∃ pick : Ideal R → Family, let row := registerRow N C i E Δ cut pick
      ActiveDirections D (sponsors N C i Δ cut) row ∧
      ∀ P ∈ sponsors N C i Δ cut, b.Assessed (row P) := by
  let row := postedRow N C i D Δ cut
  have each (P : Ideal R) : ∃ v : Family, P ∈ sponsors N C i Δ cut →
      let y := registerRow N C i E Δ cut (fun _ => v) P
      AdmitGrade D P y ∧ b.Assessed y := by
    by_cases hp : P ∈ sponsors N C i Δ cut
    · have meas := q.measured (D:=D) s hn hb hi hp srv
      have real : (row P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,hb] at h
        exact (lt_irrefl _ h).elim
      obtain ⟨v,hy⟩ := meas.deal (D:=D) (P:=P) ok hl ha
        (fun h => q.control (D:=D) s hp (real h) side) fg fh
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨if P = ⊥ then .base else v,fun _ => ?_⟩
      by_cases he : P = ⊥
      · have last : (row P).t = val b.stop := by
          change closeTime i N C P = value b.stop
          rw [closeTime,if_pos he,hb]
        obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup ok
        let z : Span := ⟨b.stop,b.stop,0,0,0,0,0⟩
        have hv := meas.plain.local (w:=z) (q:=0) hc meas.count meas.debit last.ge (fun _ => val_zero.le)
        rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
        have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
            WithGrade (row P) .base := by simp [row,registerRow,WithGrade,he,postedRow]
        dsimp only
        rw [equ]
        refine ⟨by simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH],
          Or.inl ⟨meas.count,meas.ceiling,meas.stop,?_,le_rfl,le_rfl,meas.height,meas.other⟩⟩
        simp only [QuotePanel.free,WithGrade]
        exact hv
      have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
          WithGrade (row P) v := by simp only [row,registerRow,WithGrade,ite_eq_right he,postedRow]
      dsimp only
      rw [equ]
      exact hy
    exact ⟨.base,fun h => (hp h).elim⟩
  choose pick spec using each
  exact ⟨pick,⟨fun P hp => (spec P hp).1.1,fun P hp => (spec P hp).1.2⟩,fun P hp => (spec P hp).2⟩
end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Groups72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r → Offer (venue (band h m) i) plan.terms P r

theorem fee_ratios (h m : ℕ) (hi : h ≤ 5464) :
    (pricing72 h m hi).terms.g.f = 3/100 ∧ (pricing72 h m hi).terms.h.f = 303/10000 := by
  exact (pricing72 h m hi).ratios

theorem group_allocated (f : Groups72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have bill := quoted_at hk s.sel.located.row
  have ok := audited hk s.sel.located.row
  have rates := fee_ratios h m s.high
  obtain ⟨pick,active,paid⟩ := q.negotiate (D:=plan.terms) s.sel s.count bill.stop bill.ceiling
    ok.1 ok.2.1 ok.2.2 s.service hside rates.1 rates.2 (f s cut sel)
  refine ⟨⟨Δ,rfl,pick,active,paid,?_⟩⟩
  intro src a ha hs
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (plan.stamped i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
