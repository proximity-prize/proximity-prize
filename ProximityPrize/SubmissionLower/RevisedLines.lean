import ProximityPrize.SubmissionLower.RevisedUniform
import ProximityPrize.SubmissionLower.RevisedDropped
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
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem jet_low_dim (hp : P.IsPrime) (hv : Nonconstant P 0) (hm : P ≤ stamp g w₀ z₀) :
    1 ≤ dim (jetIdeal P) := by
  have ht : (jetIdeal P).IsPrime := hp.comap _
  have hs : (jetIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  by_contra! hd
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
  let f : JetRing := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 0)
  have hw (D₀ : Ideal R) : f ∈ jetIdeal D₀ ↔ shiftCoord 0 (point g w₀ z₀) ∈ D₀ := by
    rw [jetIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
theorem Late.line_others (hl : Late N C D.gate P 1 median) (ss : WindowSurvey N G C D.slope rows)
    (s : D.safe cost) (hm : D.mass < value M) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hb : ¬ Line P) : (Γ.card:ℚ) ≤ 61/10 * area5 P 1 := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ : 1 ≤ 61/10 * area5 P 1 := by linarith only [h₀]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₁
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₁
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₁
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₁
  have hn : ¬TwoLight P := fun h => hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
  have hv' := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hd := le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
  have hu := jet_cost hl.prime hn (hl.dimP.trans hd.symm)
  rw [hl.dimP] at hu
  have h₂ : area5 P 1 ≤ 4600000000000 := by
    have hh := line_limit (A₀:={P}) ss s hm (by simpa using hl)
    simp only [sum_singleton] at hh
    obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
    norm_num [Settlement.scale] at hs
    linarith only [hh,hs]
  norm_num [p7000] at hu
  have hc := jet_count pk ht.high hs hl.prime hd hz (by linarith only [hu,h₂])
  linarith only [h₀,hu,hc]
theorem Assignment.lines (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C (e/1000) rows) (s : (Settlement.mkFrame M e i₁ j₁).safe cost)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) :
    ((failsLine Γ cut).card:ℚ) ≤ 28/1000*Settlement.scale := by
  let D := Settlement.mkFrame M e i₁ j₁
  have hgate : median < D.gate := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
  have hm := Settlement.Frame.mass_upper s
  let B₀ := failsLine Γ cut
  let R₀ := B₀.image cut
  have hh (P) (hP : P ∈ R₀) : Late N C D.gate P 1 median ∧ ¬Line P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    have h := (sel.has z hz).late hgate (by omega)
    rw [hd] at h
    exact ⟨h,hb⟩
  have hl := line_limit (A₀:=R₀) ss s hm (fun i hi => (hh i hi).1)
  rw [←fiber_sum (I₀:=R₀) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  calc
    _ ≤ ∑ i ∈ R₀, 61/10 * area5 i 1 := sum_le_sum fun i hi =>
      (hh i hi).1.line_others ss s hm pk ht (fun _ hz => hs (fiber_mem.mp hz).1)
        (sel.fiber_on hs) (hh i hi).2
    _ ≤ _ := by
      rw [←mul_sum]
      obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
