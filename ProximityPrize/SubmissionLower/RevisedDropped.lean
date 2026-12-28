import ProximityPrize.SubmissionLower.RevisedTrace
import ProximityPrize.SubmissionLower.RevisedTotals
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

variable {τ : ℚ} {z₀ : K} {h : ℕ} {J : Ideal R}
structure Interval (z τ μ E : ℚ) : Prop where
  live : 0 ≤ τ
  order : τ < z
  limit : ∃ m, z < m ∧ m < μ ∧
    house*E^2*(1673/10000) ≤ 40000000 * (m-z+1673/10000*(z-τ)) * (z-τ)

theorem Quick.small (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows)
    (sd : Interval z τ (value M) E) : area5 P 3 ≤ 40000000 := by
  obtain ⟨hs,hg,m,hz,hu,hc⟩ := sd
  have hh := speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
    (by simpa using hf) (by simp)
  simp only [sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
  have hp := house_pos
  have he := ss.scale.large
  have ht := sub_pos.mpr hg
  have hm := sub_pos.mpr hz
  have hv : 0 < (m-z+1673/10000*(z-τ)) * (z-τ) := by positivity
  apply le_of_mul_le_mul_left _ hv
  have h₀ : house * E ^ (5-3-divLevel P) ≤ house * E^2 := by
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    unfold divLevel
    split
    · simp only [show 5-3-1=1 from rfl,pow_one]
      have hh := ss.scale.ratio
      have h₁ : 1 ≤ E := by
        have hw : C ≤ G := by
          have h₀ := ss.weights.high 3
          rw [ss.weights.first] at h₀
          exact h₀
        have h₀ : (C:ℚ) ≤ G := by exact_mod_cast hw
        rw [hh] at h₀
        have hpos : (0:ℚ) < C := by exact_mod_cast ss.scale.pos
        nlinarith only [hpos,h₀]
      nlinarith
    exact le_rfl
  have hpos : 0 < house * E ^ (5-3-divLevel P) := by positivity
  rw [show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
    area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
  have h₁ := (div_le_iff₀ hpos).mp hh
  linarith only [h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 1673/10000)]
theorem Quick.axis_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 3) : TwoLight P := by
  by_contra hn
  have h := jet_cost hf.prime hn (hf.dimP.trans hd.symm)
  rw [jetMass_top hf.prime hd,hf.dimP] at h
  have he := h.trans (hf.small ss sd)
  norm_num [p7000,Dual.V] at he
theorem Quick.linked_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 2) : OneLight P := by
  by_contra hn
  have h := double_seed_price hf.prime hf.dimP hd hn
  have he := (mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
    (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ Settlement.B by norm_num [Settlement.B])) (Nat.cast_nonneg _))).trans
    (h.trans (hf.small ss sd))
  norm_num [hd,p7000,Settlement.B] at he
theorem Quick.is_parent (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : seedIdeal P = ⊥) (hv : Nonconstant P 0) (hd : dim (jetIdeal P) ≠ 1) :
    ∃ axis, Parent P axis := by
  have hh := jet_dimension hf.prime
  have he := hf.dimP
  have : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
  rcases this with h | h
  · exact ⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
  exact ⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have h₀ : area5 P 3 ≤ 42468807 := by
    exact (hf.small ss sd).trans (by norm_num)
  have h := graph_minimum (d:=2) hf.prime hf.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h (show 0 ≤ Settlement.B by norm_num [Settlement.B])).trans
    ((edge_t hf.dimP).trans h₀)
  norm_num [p7000,Settlement.B] at hh
theorem Quick.dependent_count (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hi : seedIdeal P ≠ ⊥) (hs : Nonconstant P 3) (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 371882391 * area5 P 3 := by
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using mul_nonneg (show (0:ℚ) ≤ 371882391 by norm_num)
      ((show (0:ℚ) ≤ (14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
  have he := hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := surface_charge hf.prime hf.dimP hi he hz
  have hl := (edge_three hf.prime hf.dimP hs).1
  have ht := edge_t (d:=2) hf.dimP
  norm_num [p7000,Settlement.A,Settlement.B] at hh hl ht
  linarith only [hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem mass_two_extra (hp : P.IsPrime) (hd : dim P = 3) (ht : dim (jetIdeal P) = 1) :
    jetMass P ≤ degreeG P := by
  have hm := jet_steps hp 3
  rw [first_base] at hm
  have hb : dim (base (n:=4) P) = 2 := by have := base_step (n:=4) hp;omega
  have he : base (n:=3) (base (n:=4) P) = jetIdeal P := by rw [←first_base,extra_base]
  have hp' : (base (n:=4) P).IsPrime := hp.comap _
  have h₁ := cylinder_bound (n:=3) hp' (by rw [he,hb,ht])
    (l:=[jetBox]) (by simpa [ProperList] using jet_box_good) (by rw [he,ht];rfl)
  rw [he,List.map_cons,List.map_nil] at h₁
  have hl : ProperList [ray Ω 3,carry (incl Ω 3) jetBox] := by
    apply ProperList.cons
    · simpa [ProperList] using carry_good (incl Ω 3) jet_box_good
    exact varied_good _
  have h₂ := cylinder_bound (n:=4) hp (by rw [hd,hb]) hl (by rw [hb];rfl)
  have hs := carry_ray 3
  rw [projectVar_s,segment,←S_varied] at hs
  have hy := carry_jet 3
  rw [projectVar_s] at hy
  rw [List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4 = T from T_varied.symm] at h₂
  have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
    mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
      (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
        ((List.Perm.swap S T []).cons «Y»)))
  rw [jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
  exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Quick.jet_min (hf : Quick N C z τ P) (ht : dim (jetIdeal P) = 1) (hs : Nonconstant P 3) :
    600 * jetMass P ≤ area5 P 3 := by
  have h := mass_two_extra hf.prime hf.dimP ht
  obtain ⟨h₁,h₂⟩ := edge_three hf.prime hf.dimP hs
  norm_num [Settlement.A,Settlement.B] at h₁ h₂
  linarith only [h₁,h₂,h,jetMass_nn P]
theorem two_one (hv : TwoLight P) : OneLight P := by
  by_contra hn
  obtain ⟨F,hF,H,_,hh⟩ := hv
  obtain ⟨h₀,h₁⟩ := one_free hn hF
  exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))

theorem fixed_at_zero (hz : On g w₀ P Γ) (hu : ¬ Nonconstant P 0)
    (p : Ruling.Tuned.Agreement g w₀ Δ h) (hΓ : Γ ⊆ Δ) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z) (hx : z ∈ Γ) : point g w₀ z 0 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ ∃ axis, Parent P axis) : (Γ.card:ℚ) ≤ extra3 P := by
  have h₀ := area5_floor hf.prime hf.dimP
  have h₁ : 0 ≤ area5 P 3 := by linarith only [h₀]
  have h₂ : 6700000 * area5 P 3 ≤ extra3 P := by
    unfold extra3
    split <;> linarith only [h₁]
  have h₃ : 1 ≤ extra3 P := by linarith only [h₀,h₂]
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₃
  by_cases ha : Nonconstant P 3
  case neg => exact (single_s hz ha).trans h₃
  by_cases hj : dim (jetIdeal P) = 1
  · have h₄ := hf.jet_min hj ha
    have h₅ := hf.small ss sd
    have h₆ := jet_count pk ht.high hs hf.prime hj hz (by linarith only [h₄,h₅])
    linarith only [h₄,h₆,h₁,h₂]
  have hn : seedIdeal P ≠ ⊥ := fun he => hb (hf.is_parent ss sd he hv hj)
  have h₄ := hf.dependent_count ss sd hn ha hz
  have ho : OneLight P := by
    have hl := jet_dimension hf.prime
    have hd := hf.dimP
    have he : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
    exact he.elim (hf.linked_light ss sd) (fun h => two_one (hf.axis_light ss sd h))
  rw [extra3,if_pos ho]
  linarith only [h₁,h₄]
end Iris71.Certificate.Corridor.Section
end
end
