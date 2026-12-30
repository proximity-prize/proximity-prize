import ProximityPrize.SubmissionLower.PriceLeaves13
import ProximityPrize.SubmissionLower.RevisedRetain
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000
namespace Iris71.Certificate.Corridor.Auction
theorem schedule0 : WindowRows.Scheduled 0 11912438 Interval.bill0 (Settlement.lane 0) :=
  fun _ h => by simp [Settlement.lane] at h
theorem schedule1 : WindowRows.Scheduled 1 12176043 Interval.bill1 (Settlement.lane 1) :=
  WindowRows.cons spot1_0 <|
  WindowRows.cons spot1_1 <|
  WindowRows.cons spot1_2 <|
  WindowRows.cons spot1_3 <|
  WindowRows.cons spot1_4 <|
  WindowRows.cons spot1_5 <|
  WindowRows.cons spot1_6 <|
  WindowRows.cons spot1_7 <|
  WindowRows.cons spot1_8 <|
  WindowRows.cons spot1_9 <|
  WindowRows.cons spot1_10 <|
  WindowRows.cons spot1_11 <|
  WindowRows.cons spot1_12 <|
  WindowRows.empty

theorem schedule2 : WindowRows.Scheduled 2 12559854 Interval.bill2 (Settlement.lane 2) :=
  WindowRows.cons spot2_0 <|
  WindowRows.cons spot2_1 <|
  WindowRows.cons spot2_2 <|
  WindowRows.cons spot2_3 <|
  WindowRows.cons spot2_4 <|
  WindowRows.cons spot2_5 <|
  WindowRows.cons spot2_6 <|
  WindowRows.cons spot2_7 <|
  WindowRows.cons spot2_8 <|
  WindowRows.cons spot2_9 <|
  WindowRows.cons spot2_10 <|
  WindowRows.empty

theorem schedule3 : WindowRows.Scheduled 3 12096628 Interval.bill3 (Settlement.lane 3) :=
  WindowRows.cons spot3_0 <|
  WindowRows.cons spot3_1 <|
  WindowRows.cons spot3_2 <|
  WindowRows.cons spot3_3 <|
  WindowRows.cons spot3_4 <|
  WindowRows.cons spot3_5 <|
  WindowRows.cons spot3_6 <|
  WindowRows.cons spot3_7 <|
  WindowRows.cons spot3_8 <|
  WindowRows.cons spot3_9 <|
  WindowRows.cons spot3_10 <|
  WindowRows.cons spot3_11 <|
  WindowRows.cons spot3_12 <|
  WindowRows.empty

theorem schedule4 : WindowRows.Scheduled 4 13706000 Interval.bill4 (Settlement.lane 4) :=
  WindowRows.cons spot4_0 <|
  WindowRows.empty
end Iris71.Certificate.Corridor.Auction
end

section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Auction Settlement
open scoped Classical
variable {G C : ℕ} {N : Net Ω (Fin 5)} {rows : Layers (value 11912438)}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop} {rng : Range}

theorem trim0 (reg : Register N C (15959/1000) i pool b row)
    (sv : WindowSurvey N G C (15959/1000) rows)
    (loc : Located N C rows fees (lane 0) i j)
    (src : FourSources Interval.bill0 N C rows i pool row)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) (a : Lot) :
    a.Trim (group 0 i) pool row := by
  have h := loc.row
  simp [lane] at h
end Iris71.Certificate.Corridor.ExtraJet
end
end
end

set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M G h k d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

/-- A single fixed form can occur at several parents. Their assigned sets
    are disjoint, so the fixed-form estimate is paid only once. -/
theorem Regular.invoices (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (ht : 264940000000000000 = Γ.card) (hh : Span72 h)
    (choice : (h ≤ 1475 ∧ d = 76142) ∨ (h ≤ 1626 ∧ d = 76446) ∨ (h ≤ 5505 ∧ d = 84201))
    (a : Motion) (hl : a.L ≤ 11) (ha : trimRate d ≤ a.A*Settlement.scale)
    (E : ℚ) (pick : Ideal R → Dual.Family) :
    Lens.Invoices a (sponsors N C i Δ cut) id (fun P => (registerRow N C i E Δ cut pick P).N) := by
  intro F hp hf _ hc U _ hu
  let map₀ := home N C i cut
  let B := U.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hu P hP)
  have cost : (B.card:ℚ) ≤ trimRate d * staticFee slots F ^ 3 := by
    obtain ⟨D,hD,rfl,hw⟩ := static_choice p ht choice
    obtain ⟨f,rfl⟩ := hf.of_jet
    exact static_jet hD hb hw (hc.trans_le hl) hp p hh hz
  have size : (∑ P ∈ U, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  apply size.trans
  apply (div_le_iff₀ Settlement.Frame.scale_pos).mpr
  exact cost.trans (by
    rw [mul_right_comm a.A]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (area_pos ..) _))

/-- For a nonzero, used direction the parent must pass its projection test. -/
structure ActiveDirections {E : ℚ} (a : Certificate.Interval.Terms E)
    (pool : Finset (Ideal R)) (r : Ideal R → Dual.Entry) : Prop where
  base : ∀ P ∈ pool, (r P).g ≠ 0 →
    baseProjection.Screen a.g P ∧ a.g.f * (r P).g ≤ (r P).N
  projected : ∀ P ∈ pool, (r P).h ≠ 0 →
    firstProjection.lens.Screen a.h P ∧ a.h.f * (r P).h ≤ (r P).N

structure Pricing (h M slope k : ℕ) where
  terms : Certificate.Interval.Terms (slope/1000)
  strong : Certificate.Interval.Terms (slope/1000)
  weakGOne : terms.g.gain = 1000/1000
  weakHOne : terms.h.gain = 1000/1000
  strongGOne : strong.g.gain = 1000/1000
  strongHOne : strong.h.gain = 1000/1000
  stamped : Auction.Bundle72.Lane k M terms strong (Settlement.lane k)
  early : strong.g.Y = topRate ∧ strong.h.Y = halfTop ∧
    strong.g.f = 3/100 ∧ strong.h.f = 303/10000 ∧ strong.g.A = terms.g.A ∧ strong.g.L = terms.g.L
  gates : terms.g.Y = 95307986/24914673 ∧ terms.h.Y = 3389035031273/1149396914400
  ratios : terms.g.f = 3/100 ∧ terms.h.f = 303/10000
  limits : Auction.Limits M k terms
  booked : Auction.WindowRows.Scheduled k M terms (Settlement.lane k)
  ordered : ∀ i ∈ Settlement.lane k, (Auction.book72 k i).ok k M i terms = true
  limit : terms.g.L ≤ 11
  bound : ∃ d, ((h ≤ 1475 ∧ d = 76142) ∨ (h ≤ 1626 ∧ d = 76446) ∨ (h ≤ 5505 ∧ d = 84201)) ∧
    trimRate d ≤ terms.g.A*Settlement.scale
  trim : ∀ {N : Net Ω (Fin 5)} {C G : ℕ} {rows : Layers (value M)} {i j : Bin}
    {fees : ℕ → ℕ → Prop} {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry},
    Register N C (slope/1000) i pool isAxis row →
    WindowSurvey N G C (slope/1000) rows →
    Located N C rows fees (Settlement.lane k) i j →
    FourSources terms N C rows i pool row →
    TagShadow N C (gateTime j) (304/100) →
    ∀ a : Auction.Lot, a.Trim (Auction.group k i) pool row

end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Ruling.Tuned
open Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {g : Decoders} {w : K} {t : Finset K} {h m : ℕ}
variable {N : Net Ω (Fin 5)} {rows : Layers (Dual.val (panel h m).mass)} {i j : Iris71.Certificate.Corridor.Bin}

def pricing72 (h m : ℕ) (hh : h ≤ 5505) :
    Section.Pricing h (panel h m).mass (panel h m).slope (band h m) := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · refine ⟨Interval.bill0, Interval.highBill0, rfl,rfl,rfl,rfl, Iris71.Certificate.Corridor.Auction.bills0, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, limits0, schedule0, ordered0, by norm_num [Interval.bill0,Interval.mg0], ?_, ?_⟩
    · refine ⟨76142, Or.inl ⟨by omega, rfl⟩, ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill0,Interval.mg0,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ reg sv loc src tag a
    exact ExtraJet.trim0 reg sv loc src tag a
  · refine ⟨Interval.bill1, Interval.highBill1, rfl,rfl,rfl,rfl, Iris71.Certificate.Corridor.Auction.bills1, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, limits1, schedule1, ordered1, by norm_num [Interval.bill1,Interval.mg1], ?_, ?_⟩
    · refine ⟨76142, Or.inl ⟨by omega, rfl⟩, ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill1,Interval.mg1,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
    simp [group,quota] at hq
  · refine ⟨Interval.bill2, Interval.highBill2, rfl,rfl,rfl,rfl, Iris71.Certificate.Corridor.Auction.bills2, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, limits2, schedule2, ordered2, by norm_num [Interval.bill2,Interval.mg2], ?_, ?_⟩
    · refine ⟨76142, Or.inl ⟨by omega, rfl⟩, ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill2,Interval.mg2,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
    simp [group,quota] at hq
  · refine ⟨Interval.bill3, Interval.highBill3, rfl,rfl,rfl,rfl, Iris71.Certificate.Corridor.Auction.bills3, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, limits3, schedule3, ordered3, by norm_num [Interval.bill3,Interval.mg3], ?_, ?_⟩
    · refine ⟨76446, Or.inr (Or.inl ⟨by omega, rfl⟩), ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill3,Interval.mg3,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
    simp [group,quota] at hq
  · refine ⟨Interval.bill4, Interval.highBill4, rfl,rfl,rfl,rfl, Iris71.Certificate.Corridor.Auction.bills4, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, limits4, schedule4, ordered4, by norm_num [Interval.bill4,Interval.mg4], ?_, ?_⟩
    · refine ⟨84201, Or.inr (Or.inr ⟨by omega, rfl⟩), ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill4,Interval.mg4,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
    simp [group,quota] at hq
end Atlas71.Physical.Mixed.Numeric
end
end
end

section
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

/-- A projection can only be used if the residual count pays the required rate. -/
def assign (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) : Dual.Family :=
  if P = ⊥ then .base
  else if firstProjection.lens.Screen D.h P ∧ D.h.f*r.H ≤ r.N then
    if baseProjection.Screen D.g P ∧ D.g.f*r.G ≤ r.N then .full else .front
  else .base

theorem assign_ok (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) :
    let z := {r with family := assign D P r}
    (z.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*z.g ≤ z.N) ∧
    (z.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*z.h ≤ z.N) := by
  dsimp only [Dual.Entry.g,Dual.Entry.h,assign]
  split_ifs <;> simp_all [Dual.Family.useG,Dual.Family.useH]

def choose (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) (P : Ideal R) : Dual.Family :=
  assign D P (registerRow N C i E Δ cut (fun _ => .base) P)

def postedRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :=
  registerRow N C i E Δ cut (choose N C i D Δ cut)

theorem postings_active (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :
    ActiveDirections D (sponsors N C i Δ cut) (postedRow N C i D Δ cut) := by
  have hr (P : Ideal R) : postedRow N C i D Δ cut P =
      let z := registerRow N C i E Δ cut (fun _ => .base) P
      {z with family := assign D P z} := by
    by_cases hp : P = ⊥
    · simp only [postedRow,registerRow,assign,ite_eq_left hp]
    simp only [postedRow,choose,registerRow,ite_eq_right hp]
  constructor
  · intro P _
    rw [hr]
    exact (assign_ok D P _).1
  · intro P _
    rw [hr]
    exact (assign_ok D P _).2
end Iris71.Certificate.Corridor.Section
end
end
end

section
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
end
