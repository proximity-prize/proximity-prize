import ProximityPrize.SubmissionLower.RevisedMixed
import ProximityPrize.SubmissionLower.RevisedSprint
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
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def badOwner (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  P ≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => badOwner N C (home N C i₁ cut z)
def failsLine (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 1 ∧ ¬Line (cut z)
def failsSurface (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 2 ∧ ¬Surface (cut z)
def keepOnly (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => Usable N C i₁ (cut z)
def extra3 (P : Ideal R) : ℚ :=
  if OneLight P then 371882391 * area5 P 3 else 6700000 * area5 P 3

theorem Assignment.keep (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (hc : median < value i₁.stop) : Regular N C i₁ j₁ g w₀ Γ (keepOnly N C i₁ Γ cut) cut :=
  ⟨sel,hc,Finset.filter_subset ..,fun _ h => (mem_filter.mp h).2⟩
theorem Assignment.cover (sel : Assignment N C (gateTime j₁) g w₀ Γ cut) (i₁ : Bin) : (Γ.card:ℚ) ≤ (keepOnly N C i₁ Γ cut).card + (Section.divisors Γ cut).card +
    (drops N C i₁ Γ cut).card + (pointsOnly Γ cut).card +
    (failsLine Γ cut).card + ((failsSurface Γ cut).card:ℚ) := by
  have hc : Γ ⊆ keepOnly N C i₁ Γ cut ∪ (Section.divisors Γ cut ∪ (drops N C i₁ Γ cut ∪
      (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))) := by
    intro z hz
    simp only [keepOnly,Section.divisors,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
    by_cases ht : dim (cut z) = 4
    · exact .inr (.inl ht)
    by_cases hb : badOwner N C (home N C i₁ cut z)
    · exact .inr (.inr (.inl hb))
    by_cases h₀ : dim (cut z) = 0
    · exact .inr (.inr (.inr (.inl h₀)))
    by_cases hl : dim (cut z) = 1 ∧ ¬Line (cut z)
    · exact .inr (.inr (.inr (.inr (.inl hl))))
    by_cases hs : dim (cut z) = 2 ∧ ¬Surface (cut z)
    · exact .inr (.inr (.inr (.inr (.inr hs))))
    have h₅ := (sel.has z hz).proper
    left
    refine ⟨by omega,by omega,?_,fun he => Classical.byContradiction fun h => hb ⟨he,h⟩⟩
    intro hd
    have hh : dim (cut z) = 1 ∨ dim (cut z) = 2 := by omega
    rcases hh with hh|hh
    · exact .inl ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hl ⟨hh,h⟩⟩
    exact .inr ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hs ⟨hh,h⟩⟩
  have hu := Finset.card_le_card hc
  have hv : Γ.card ≤ (keepOnly N C i₁ Γ cut).card + ((Section.divisors Γ cut).card +
      ((drops N C i₁ Γ cut).card + ((pointsOnly Γ cut).card +
      ((failsLine Γ cut).card + (failsSurface Γ cut).card)))) := by
    apply le_trans hu
    iterate 4
      apply le_trans (card_union_le _ _)
      apply Nat.add_le_add_left
    exact card_union_le _ _
  simp only [←add_assoc] at hv
  exact_mod_cast hv
theorem Assignment.quick_bill (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C E rows) (hg : value i₁.stop ≤ gateTime j₁)
    (hd : ∀ P : Ideal R, Quick N C (gateTime j₁) (value i₁.stop) P → (¬∃ axis, Parent P axis) →
      ∀ Δ ⊆ Γ, On g w₀ P Δ → (Δ.card:ℚ) ≤ extra3 P)
    (hm : gateTime j₁ < m₀) (hu : m₀ < value M)
    {u w : ℚ} (hp : 0 ≤ u)
    (hq : 371882391 * (house*E) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hr : 6700000 * (house*E^2) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hc : w ≤ u*((m₀-gateTime j₁)/(m₀-value i₁.stop)))
    (hx : u*(1673/10000) ≤ x*(m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop))) :
    ((drops N C i₁ Γ cut).card:ℚ) +
      w*Census.scale*(∑ i ∈ (Section.divisors Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  let B₀ := drops N C i₁ Γ cut
  let R₀ := B₀.image (home N C i₁ cut)
  have hh (P) (hP : P ∈ R₀) : Quick N C (gateTime j₁) (value i₁.stop) P ∧ ¬∃ axis, Parent P axis := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hne,hbad⟩ := mem_filter.mp hz
    have h₀ := seated N C i₁ (cut z)
    obtain ⟨hp,hd,hv⟩ := h₀.real hne
    refine ⟨⟨hp,hd,hv,?_⟩,?_⟩
    · intro J hj hJ he
      have h := (sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
      rw [he] at h
      exact h
    rintro ⟨axis,h⟩
    exact hbad (by rw [h.axis_eq];exact h)

  let V₀ := (Section.divisors Γ cut).image cut
  have hv (i) (hi : i ∈ V₀) : Pick N C (gateTime j₁) i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨sel.has v h,h'⟩
  have hh' := speed ss (by unfold value rat; positivity) hg hm hu (fun i hi => (hh i hi).1) hv
  have hs : 0 ≤ Census.scale := by norm_num [Census.scale]
  have he : u*Census.scale*((∑ i ∈ R₀, fiveCost (divLevel i) E i 3 * (gateTime j₁-value i₁.stop))+
      ((m₀-gateTime j₁)/(m₀-value i₁.stop))*∑ i ∈ V₀, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop) from
      add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
    linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
  rw [mul_add,mul_sum] at he
  refine le_trans (add_le_add ?_ ?_) he
  swap
  ·
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _ => fiveCost_nn ss.scale.large))
    linarith only [mul_le_mul_of_nonneg_right hc hs]
  rw [← fiber_sum (I₀:=R₀) B₀ (home N C i₁ cut) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (b:=∑ i ∈ R₀, extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
  ·
    intro P hP
    refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
    · exact fun _ hz => (mem_filter.mp (fiber_mem.mp hz).1).1
    intro z hz f hf
    obtain ⟨hz,he⟩ := fiber_mem.mp hz
    rw [←he] at hf
    exact sel.onMark z (mem_filter.mp hz).1 ((seated N C i₁ (cut z)).cover hf)
  let y := u*Census.scale
  intro i hi
  rw [fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
  apply (le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
  have ha := area5_nn i 3

  have ht₁ := mul_le_mul_of_nonneg_left hq ha
  have ht₀ := mul_le_mul_of_nonneg_left hr ha
  by_cases hv' : OneLight i <;>
    norm_num [divLevel,hv',extra3,y] <;> linarith only [ht₁,ht₀]
end Iris71.Certificate.Corridor.Section
end
end
