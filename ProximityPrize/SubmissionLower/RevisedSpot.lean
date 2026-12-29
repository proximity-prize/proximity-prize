import ProximityPrize.SubmissionLower.RevisedPick
import ProximityPrize.SubmissionLower.RevisedWave
import ProximityPrize.SubmissionLower.FarePoint7112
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

structure Witness (b : QuotePanel) (r : Entry) : Prop where
  plain : b.sheet.law.Paid r (fun _ => 0)
  early : r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

theorem Witness.apply (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (hs : val 215000 ≤ r.t) (ht : r.t ≤ val b.stop)
    (hn : 0 ≤ r.N) (hc : r.N ≤ 265) (hq : 0 ≤ r.Q) (hm : r.Q ≤ rat 200 b.sheet.law.hi)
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
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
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
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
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
    have hc : (fiber Δ (home N C i cut) P).card ≤ 264940000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)
end Iris71.Certificate.Corridor.Section
end
end
