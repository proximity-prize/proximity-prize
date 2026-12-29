import ProximityPrize.SubmissionLower.RevisedOrigin
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- AtlasFamily71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem W_positive : (0:ℚ) < p.W := by
  rw [p.W_expr]
  have := p.β_pos
  have := Dual.V_pos
  positivity
theorem inside (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hF : Clocked N p.π p.D (unitC C))
    (hP : Parent P axis) (ha : z+r ≤ age N C P)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b r)
    (hh : ∀ i ∈ U₀, P ≤ M i) :
    (∑ i ∈ U₀, p.payment E b r (M i) (d₀ i)) ≤ p.actual E axis P / (E*Dual.V) := by
  have hi := p.ind hP.prime hP.seeds
  have hd : dim (p.image P) = 2 := Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
  have hz (i : ι) : baseTime z b (d₀ i) ≤ z := by unfold baseTime;split <;> linarith
  have he := hF.inside (W:=p.W) (a:=z+r) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    (z:=fun i => baseTime z b (d₀ i)) (low:=fun _ => childFloor (z+r) z s r)
    (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
    (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
    (fun i h => p.site_child q hs (hp i h) (ht i h) (z+r))
    (by
      intro i h
      obtain ⟨Q,hQ⟩ := p.child_probe q (hp i h)
      exact ⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
    (by
      intro i h j hj _
      apply (hz i).trans
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by
      intro i h
      rw [p.height_eq hP.prime hi]
      exact ha) (fun i _ => (hz i).trans (by linarith))
  have hfix : (∑ i ∈ U₀, rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
      (p.cost E (M i) (d₀ i)) (d₀ i) 2) = ∑ i ∈ U₀, p.payment E b r (M i) (d₀ i) :=
    sum_congr rfl (fun i h => Pane.cash_eq hr (hp i h).small)
  rw [hfix,←p.weight_parent hs hP] at he
  exact (le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
    (le_of_mul_le_mul_right he (Pane.mass_positive hs axis))) p.W_positive)
end Projection
end Iris71.Geo
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 3100000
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
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
/-- Each nonempty group of children is paid by the height of its common parent. -/
theorem Regular.control {lanes : List Bin} (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f lanes i j)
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

def PricedEarly (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val z.H ∧ r.sJ ≤ val z.H ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Parents72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → 0 < r.N → PricedEarly (venue (band h m) i) r

theorem early_of_parents (f : Parents72) : Early72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn cost stop
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hstop := (quoted_at hk s.sel.located.row).stop
  have hne : P ≠ ⊥ := by
    intro he
    change closeTime i N C P < value (venue (band h m) i).stop at stop
    rw [closeTime,if_pos he,hstop] at stop
    exact (lt_irrefl _ stop)
  exact ⟨q.control (D:=plan.terms) s.sel hp hne hside,f s cut sel P hp hne hn cost stop⟩
end Atlas71.Physical.Mixed.Numeric
end
end
