import ProximityPrize.SubmissionLower.RevisedProject
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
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
variable {i j : Bin} {k f : ℕ} {p₁ : Projection} {L : Layers (value M)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_control (s : Selection N G C E L f (Settlement.lane k) i j)
    (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (I₀ : Finset (Ideal R)) (u ℓ : Ideal R → ℚ)
    (hn : ∀ a ∈ I₀, Pick N C (gateTime j) a ∧ independent p₁.e a ∧ rankKid a ≤ 1)
    (hq : ∀ a ∈ I₀, ∀ t : ℚ, Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
      (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
    (hh : ∀ a ∈ I₀, 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000)) :
    (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range s.located.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
  have hw : p₁.AtClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
      (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) := by
    intro i₀ hi hR j₀ d hj he hd hu
    refine hF.clock.child_layer_clock (L:=p₁.image) (U:=I₀) (q:=u) (k:=rankKid) (ℓ:=ℓ)
      hj hd he hu hg hc (h₁.trans h₂) (Dual.val_nn _)
      (fun a ha b hb h => (hn a ha).1.antichain (hn b hb).1
        (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h))
      ?_ (fun a ha => (hn a ha).2.2) (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2.trans hmon)
    intro a ha
    rw [hd.volume]
    exact hq a ha _
  by_contra! hu
  apply s.located.upper
  have hw' := hw.weaken hg hc hu
  rcases hp with rfl|rfl
  · exact Or.inl hw'
  exact Or.inr hw'

theorem span_stop (ht : median < value i.stop) : median-beginAt ≤ value (i.stop-215000) := by
  have hc : 215000 ≤ i.stop := Dual.val_le.mp (begin_lt.trans ht).le
  refine (sub_le_sub ht.le le_rfl).trans ?_
  unfold beginAt value rat
  rw [Nat.cast_sub hc,sub_div]

theorem side_receipt (s : Selection N G C E L f (Settlement.lane k) i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, sideRent p₁ E a) < rat 200 i.hi := by
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hc := clock_control s hp hF A₀ (sideCost p₁ E) (fun _ => median-beginAt)
    (fun a ha => ⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
    (fun a ha t => by rw [he a ha]; exact (hs a ha).site s.survey.weights s.survey.scale t)
    (fun _ _ => ⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
  apply lt_of_eq_of_lt _ hc
  apply sum_congr rfl
  intro a ha
  rw [he a ha]
  rfl

theorem side_total (s : Selection N G C E L f (Settlement.lane k) i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, edgeCost p₁.u a 1) ≤ rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt) := by
  have hh := (side_receipt s ht hp hF hs).le
  simp only [sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
  have hu := (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
    (pow_pos s.survey.scale.large _))).mp hh
  rw [mul_comm] at hu
  exact (le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu

theorem Regular.joined (reg : Regular N C i j g w₀ Γ Δ cut) (s : Selection N G C E L f (Settlement.lane k) i j)
    (hs : ∀ a ∈ A₀, Side N C j firstProjection a) (hn : ∀ a ∈ A₀, ¬ Surface a) :
    reg.children.due firstProjection E + (∑ a ∈ A₀, sideRent firstProjection E a) < rat 200 i.hi := by
  let J₀ := kids Δ cut
  let R₀ := J₀ ∪ A₀
  let ℓ (a : Ideal R) := if a ∈ A₀ then median-beginAt else reg.children.hours a
  let y (a : Ideal R) := if a ∈ A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hdis : Disjoint J₀ A₀ := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    have h := (reg.kid ha).2.2.2
    rw [he a hx] at h
    exact hn a hx ((h.resolve_left (by omega)).2)
  have hq (a) (ha : a ∈ R₀) : Pick N C (gateTime j) a ∧ independent firstProjection.e a ∧ rankKid a ≤ 1 := by
    rcases mem_union.mp ha with h|h
    · have hh := (reg.kid h).2.2.2
      exact ⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
    exact ⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
  have hℓ (a) (ha : a ∈ R₀) : 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000) := by
    unfold ℓ
    split <;> rename_i h
    · exact ⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
    have ht := (mem_union.mp ha).resolve_right h
    exact ⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
  have hh := clock_control s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
    intro a ha t
    by_cases h : a ∈ A₀
    · simp only [ℓ,y,if_pos h,he a h]
      exact (hs a h).site s.survey.weights s.survey.scale t
    simp only [ℓ,y,if_neg h]
    have ht := (mem_union.mp ha).resolve_right h
    exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
      (reg.children.later a ht) t) hℓ
  apply lt_of_eq_of_lt _ hh
  rw [show R₀ = J₀ ∪ A₀ from rfl,sum_union hdis]
  congr 1
  · unfold Auction.Children.due
    apply sum_congr (show reg.children.nodes = J₀ from rfl)
    intro a ha
    have hn := Finset.disjoint_left.mp hdis ha
    simp only [ℓ,y,if_neg hn]
    rfl
  apply sum_congr rfl
  intro a ha
  simp only [ℓ,y,if_pos ha,he a ha]
  rfl
end Iris71.Certificate.Corridor.Section
end
end
