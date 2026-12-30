import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.QuinticPanel0N11
import ProximityPrize.SubmissionLower.Frost092

set_option linter.all false
set_option Elab.async false

section UnitRevisedSupplement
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
  have hi := loc.row
  simp [Settlement.lane] at hi
end Iris71.Certificate.Corridor.ExtraJet
end
end
end UnitRevisedSupplement

section UnitRevisedInvoice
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
    (choice : (h ≤ 1475 ∧ d = 76142) ∨ (h ≤ 1626 ∧ d = 76446) ∨ (h ≤ 5516 ∧ d = 84060))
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
  bound : ∃ d, ((h ≤ 1475 ∧ d = 76142) ∨ (h ≤ 1626 ∧ d = 76446) ∨ (h ≤ 5516 ∧ d = 84060)) ∧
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

def pricing72 (h m : ℕ) (hh : h ≤ 5516) :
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
    · refine ⟨84060, Or.inr (Or.inr ⟨by omega, rfl⟩), ?_⟩
      norm_num [trimRate,Dual.V,Interval.bill4,Interval.mg4,Settlement.scale]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hq
    simp [group,quota] at hq
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedInvoice

section UnitRevisedPick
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
end UnitRevisedPick
