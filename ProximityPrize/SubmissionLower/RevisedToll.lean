import ProximityPrize.SubmissionLower.RevisedSurplus
import ProximityPrize.SubmissionLower.RevisedInterval
import ProximityPrize.SubmissionLower.RevisedDuplex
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
variable {i j : Bin} {k f h e : ℕ} {L : Layers (value M)} {I₀ : Finset (Ideal R)} {box : Ideal R → Finset K}
def supplement (I₀ : Finset (Ideal R)) := I₀.filter includeSide
structure Irregular (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) (I₀ : Finset (Ideal R)) : Prop where
  pick : ∀ J ∈ I₀, Pick N C (gateTime j) J
  dimP : ∀ J ∈ I₀, dim J = 2
  non : ∀ J ∈ I₀, ¬ Surface J
namespace Irregular
variable (q₀ : Irregular N C j I₀)
include q₀
theorem left (h : J ∈ supplement I₀) : Side N C j firstProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right (h : J ∈ supplement I₀) : Side N C j secondProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late (sd : median < gateTime j) (h : J ∈ I₀) : Late N C (gateTime j) J 2 median := by
  have he := (q₀.pick J h).late sd (q₀.dimP J h).le
  rwa [q₀.dimP J h] at he
theorem toll (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hd : (Settlement.mkFrame M e i j).safe (Settlement.price k i)) (ok : check k M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 250220000000000000 = Γ.card)
    (hs : ∀ J ∈ I₀, box J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (box J)) :
    (∑ J ∈ I₀, ((box J).card:ℚ)) ≤
      ((∑ i' ∈ supplement I₀, sideRent firstProjection ((e:ℚ)/1000) i') +
       (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let D := Settlement.mkFrame M e i j
  have hc := envelope s hd ok
  have hdt : D.safe (Settlement.price k i) := hd
  have h₀ : median = Settlement.mid := by norm_num [median,value,rat,Settlement.mid]
  have h₁ : beginAt = Settlement.start := by norm_num [beginAt,value,rat,Settlement.start]
  have h₂ : firstProjection.β = Settlement.B := by norm_num [firstProjection,Projection.β,Settlement.B]
  have h₃ : secondProjection.β = Settlement.A := by norm_num [secondProjection,Projection.β,Settlement.A]
  have h₄ : median < value i.stop := lt_of_eq_of_lt h₀ hd.2.2.1
  have h₅ : median < gateTime j := h₄.trans (Settlement.Frame.ordered hd).2.2.1
  have hx : (∑ i ∈ supplement I₀,edgeCost S i 1) ≤ D.left := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
      s.survey.left (fun _ h => q₀.left h)
    rw [h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have hy : (∑ i ∈ supplement I₀,edgeCost T i 1) ≤ D.right := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
      s.survey.right (fun _ h => q₀.right h)
    rw [h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have he : (∑ J ∈ I₀,area5 J 2) ≤ D.surfaces :=
    surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h => q₀.late h₅ h)
  obtain ⟨_,_,_,_,_,_,hl,hr,_⟩ := hdt
  have hs' (J) (hJ : J ∈ I₀) (hi : includeSide J) : J ∈ supplement I₀ := mem_filter.mpr ⟨hJ,hi⟩
  have hh : (∑ J ∈ I₀, ((box J).card:ℚ)) ≤ ∑ J ∈ I₀, budgetSide D J := by
    apply sum_le_sum
    intro a ha
    apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
      ((single_le_sum (f:=fun J => area5 J 2) (fun _ _ => area5_nn ..) ha).trans he) hc
    · exact fun h => (single_le_sum (f:=fun J => edgeCost S J 1)
        (fun _ hj => edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
    exact fun h => (single_le_sum (f:=fun J => edgeCost T J 1)
        (fun _ hj => edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
  have hy' := mul_le_mul_of_nonneg_left he (show 0 ≤ D.rate from
    (show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left ..))
  let coeff := (Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
  have hpay : (∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)*Settlement.scale =
      coeff * ∑ a ∈ supplement I₀, edgeCost S a 1 := by
    simp only [sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
    change (Settlement.mid-Settlement.start)*((∑ a ∈ supplement I₀,edgeCost S a 1)/
      (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale = _
    unfold coeff;ring
  have hnon : 0 ≤ ∑ a ∈ supplement I₀, edgeCost S a 1 :=
    sum_nonneg fun a ha => edge_nn S_good (q₀.left ha).size
  have hex : (14860000000-coeff)*(∑ a ∈ supplement I₀, edgeCost S a 1) ≤ D.extra :=
    mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
  simp only [budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
  change _ ≤ ((∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
  rw [add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
  unfold supplement at *
  linarith only [hh,hy',hex,hy]
end Irregular

def spill (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ a ∈ supplement ((failsSurface Γ cut).image cut), sideRent firstProjection E a

theorem Assignment.irregular (sel : Assignment N C (gateTime j) g w₀ Γ cut) :
    Irregular N C j ((failsSurface Γ cut).image cut) := by
  have hh (P) (hP : P ∈ (failsSurface Γ cut).image cut) :
      Pick N C (gateTime j) P ∧ dim P = 2 ∧ ¬Surface P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    exact ⟨sel.has z hz,hd,hb⟩
  exact ⟨fun i h => (hh i h).1,fun i h => (hh i h).2.1,fun i h => (hh i h).2.2⟩

theorem Assignment.surfaces (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hd : (Settlement.mkFrame M e i j).safe (Settlement.price k i)) (ok : check k M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 250220000000000000 = Γ.card) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (spill Γ cut (e/1000) + (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)

theorem Regular.net_credit (reg : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j) :
    0 ≤ spill Γ cut E ∧ reg.children.due firstProjection E + spill Γ cut E < rat 200 i.hi := by
  have h := reg.toAssignment.irregular
  exact ⟨sum_nonneg (fun _ hx => (h.left hx).rent_nn s.survey.scale.large),
    reg.joined s (fun _ hx => h.left hx) (fun a hx => h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end
