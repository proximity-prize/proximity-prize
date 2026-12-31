import ProximityPrize.SubmissionLower.RevisedGuide
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.RevisedBroad
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.RevisedKids

section PackRevisedUniform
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
theorem Late.threeJets (hl : Late N C z P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem uniform (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5)
    (hl : ∀ i ∈ A₀, Late N C D.gate i d median)
    (hp : ∀ i ∈ A₀, Nonempty (Probe N whole i 5 (normal5 b₁ G C d))) :
    (∑ i ∈ A₀, area5 i d) ≤ house*D.slope^(5-d-b₁)*D.blend (markAt d) / width5 D.cut d median := by
  have hg : D.cut < D.gate := (Settlement.Frame.ordered s).2.1
  have hc : median < D.cut := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans s.2.2.2.1
  have hz := hc.trans hg
  have ht := s.2.2.2.2.1
  have hv := mark_le hz hd
  have hn : 0 ≤ markAt d := by
    have h₀ := lastAt_pos.le
    have h₁ := h₀.trans last_lt.le
    interval_cases d <;> first | exact le_rfl | exact h₀ | exact h₁
  have hh := Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
    (z:=fun _ => markAt d) (q:=fun i => fiveCost b₁ D.slope i d)
    (k:=fun _ => d) (y₀:=fun _ => stair D.gate median)
    (ℓ:=fun i => fiveCost b₁ D.slope i d * width5 D.gate d median) (fun _ => 0) ss.five
    (fun i hi j hj h => prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
      (by rw [(hl i hi).dimP,(hl j hj).dimP]))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha _ _ => reach hz hd le_rfl ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ j _ _ hj => under hz hz.le j hj)
    (fun _ _ => Or.inl rfl) hn hv
    (fun i _ => mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
    (fun _ _ => le_rfl) ht hm
    (fun a ha i _ => by rw [mul_zero,add_zero];exact (stair_eq hz hd hz.le ha _).le)
  simp only [sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
  have hx : 0 < D.mass-D.gate+1673/10000*(D.gate-markAt d) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
  have hu := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact hh :
      ((∑ i ∈ A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
        (D.mass-D.gate+1673/10000*(D.gate-markAt d)) ≤ 1673/10000)
  have hw : width5 D.cut d median ≤ width5 D.gate d median := by
    have hp := lastAt_pos
    have hq := hp.trans last_lt
    have hr := hq.trans begin_lt
    have h₁ := sub_pos.mpr last_lt
    have h₂ := sub_pos.mpr (last_lt.trans begin_lt)
    have h₃ := sub_pos.mpr begin_lt
    interval_cases d <;> simp only [width5] <;>
      apply mul_le_mul_of_nonneg_left <;> first | positivity | linarith only [hg]
  apply (le_div_iff₀ (width5_pos hc le_rfl _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _ => area5_nn i d)))
  rw [div_mul_eq_mul_div] at hu
  rw [mul_comm (house*_)]
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu

theorem line_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 1 median) :
    (∑ i ∈ A₀, area5 i 1) ≤ D.lines := by
  have hh := uniform ss s hm (by decide : 1 ≤ 2) (by decide : 1+1 ≤ 5) hl
    (fun i hi => (hl i hi).threeJets ss.weights)
  simp only [width5,markAt,show lastAt = Settlement.last by norm_num [lastAt,Settlement.last],
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh

theorem surface_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 2 median) :
    (∑ i ∈ A₀, area5 i 2) ≤ D.surfaces := by
  have hh := uniform ss s hm (by decide : 2 ≤ 2) (by decide : 2+0 ≤ 5) hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))
  simp only [width5,markAt,
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedUniform

section PackRevisedDropped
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
end PackRevisedDropped

section PackRevisedLines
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
  have h₂ : area5 P 1 ≤ 8700000000000 := by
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
    ((failsLine Γ cut).card:ℚ) ≤ 33/1000*Settlement.scale := by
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
end PackRevisedLines

section PackRevisedSurplus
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
variable {h : ℕ} {D : Settlement.Frame}
theorem still_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h) :
    (Γ.card:ℚ) ≤ Ruling.Tuned.trimRate 84286 * jetMass P ^ 3 := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hnz : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
  rw [hh] at hx ⊢
  exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h => hz z h _ hv)

theorem defective (hp : P.IsPrime) (hd : dim P = 2) (hm : ¬ TwoLight P)
    (hj : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h)
    (h₁ : area5 P 2 ≤ D.surfaces) (h₂ : D.surfaces < 11*Settlement.p) :
    (Γ.card:ℚ) ≤ D.rate * area5 P 2 := by
  have hm' := jet_cost hp hm (hd.trans hj.symm)
  rw [hd] at hm'
  have hx := jetMass_nn P
  have hp₀ : 0 < Settlement.p := by norm_num [Settlement.p]
  have he : jetMass P ≤ D.surfaces/Settlement.p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [mul_comm]
    exact hm'.trans h₁
  have hy : jetMass P < 11 := he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
  have hv := still_static hp hj hz hs hy pk hn ht
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
  rw [←pow_succ] at hb
  have hr : 16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p ≤ D.rate :=
    le_max_right _ _
  have hc : Ruling.Tuned.trimRate 84286 ≤ 16/10000*Settlement.scale := by
    norm_num [Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
  calc
    _ ≤ _ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num [Settlement.scale] : (0:ℚ) ≤ 16/10000*Settlement.scale)
    _ = (16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P) := by field_simp
    _ ≤ _ := mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
      ((show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left _ _))

def includeSide (P : Ideal R) : Prop := Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (J : Ideal R) := 14860000000 * edgeCost S J 1 + 29300000 * edgeCost T J 1
def budgetSide (D : Settlement.Frame) (J : Ideal R) :=
  D.rate * area5 J 2 + if includeSide J then bothFees J else 0

theorem surplus (hp : P.IsPrime) (hd : dim P = 2)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hn : 264940000000000000 = Δ.card)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hb : ¬ Surface P)
    (ha : area5 P 2 ≤ D.surfaces) (hc : D.surfaces < 11*Settlement.p)
    (h₅ : includeSide P → edgeCost S P 1 ≤ 3160590)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 35650000) :
    (Γ.card:ℚ) ≤ budgetSide D P := by
  have h₀ := area5_floor hp hd
  have h₃' := area5_nn P 2
  have ht' := edge_nn (d:=1) T_good hd
  have hs' := edge_nn (d:=1) S_good hd
  have h₁ : D.rate * area5 P 2 ≤ budgetSide D P := by
    apply le_add_of_nonneg_right
    split
    · unfold bothFees; positivity
    exact le_rfl
  have h₄' : 14175 * area5 P 2 ≤ D.rate * area5 P 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
  have h₂ : 1 ≤ budgetSide D P := by norm_num at h₀; linarith only [h₀,h₁,h₄']
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have hh₀ : P ≤ stamp g w₀ z := fun _ h => hz z hz' _ h
  have he := jet_low_dim hp hv hh₀
  have hj := (jet_dimension hp).1.trans hd.le
  by_cases hh : TwoLight P
  · have hi : includeSide P := ⟨h₃,h₄,two_one hh⟩
    have h₇ : seedIdeal P ≠ ⊥ := fun h => hb ⟨hp,hd,h,hv,hh⟩
    have hf : pEquation ∉ P := by
      intro he
      have hx := (graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
      norm_num [p7000] at hx
    have hu := edge_charge (d:=1) hp hd h₇ hf hz
    rw [budgetSide,if_pos hi,bothFees]
    norm_num [p7000] at hu
    linarith only [hu,ht',hs',h₄',h₃']
  by_cases hf : dim (jetIdeal P) = 2
  · exact (defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg =>
    have hy := seed_price (n:=p7000) hp (by rw [hd,h₈]) (.inr ⟨rfl,hL⟩)
    rw [hd] at hy
    norm_num [p7000,Settlement.B] at hy
    norm_num [Settlement.p] at hc
    have ht' := jet_count pk ht.high hs hp h₈ hz (by linarith only [ha,hc,hy])
    linarith only [hy,ht',h₄',h₁,h₃']
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,if_pos hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hp hd h₈ hI
    have hu := jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₄',h₃',hv',ht',hs']
  have hu := broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
  linarith only [hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedSurplus

section PackRevisedInterval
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
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement

def screen (d : Settlement.Frame) :=
  house*d.slope^2*(1673/10000) ≤
    40000000 * (d.mass-d.gate+1673/10000*(d.gate-d.stop)) * (d.gate-d.stop) ∧ d.surfaces < 11*Settlement.p
instance (d : Settlement.Frame) : Decidable (screen d) := by unfold screen;infer_instance
def checkList (ls : List Bin) (M e : ℕ) :=
  ls.all fun i => ls.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check (k M e : ℕ) := checkList (lane k) M e
theorem certified0 : check 0 11912438 15959 = true := by decide +kernel
theorem certified1 : check 1 12176043 16374 = true := by decide +kernel
theorem certified2 : check 2 12559854 17555 = true := by decide +kernel
theorem certified3 : check 3 12096628 16095 = true := by decide +kernel
theorem certified4 : check 4 13706000 10751 = true := by decide +kernel
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified (h m : ℕ) : check (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
  split_ifs
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem envelope (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_interval (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  lineBill (kids (keepOnly N C i Γ cut) cut) (fun a => closeTime i N C (seating N C i a))

def paid (d : Settlement.Frame) := d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : TagShadow N C (gateTime j) (304/100) → ceilingFee (mkFrame M e i j) ≤ loss) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_interval s hs ok
  have hs₀ : median < value i.stop := by
    have h₀ := hd.2.2.1
    change mid < value i.stop at h₀
    exact lt_of_eq_of_lt (by norm_num [median,mid,value,rat]) h₀
  have hsg : value i.stop < gateTime j := hwin.order
  have hgd : gateTime j < d.mass := hd.2.2.2.2.1
  have hμ : d.mass < value M := Frame.mass_upper hs
  have h₀ : house*d.slope^3/(lastAt*beginAt*median*gateTime j) ≤ d.j*scale := by
    have hx : lastAt = Settlement.last := by norm_num [lastAt,Settlement.last]
    have hy : beginAt = Settlement.start := by norm_num [beginAt,Settlement.start,value,rat]
    have hz : median = Settlement.mid := by norm_num [median,Settlement.mid,value,rat]
    rw [hx,hy,hz]
    exact Frame.points_allow hd
  have h₁ : 2*(house*d.slope^2*710000000/(gateTime j-lastAt)) ≤ d.j*scale := by
    rw [show lastAt = Settlement.last by norm_num [lastAt,Settlement.last]]
    exact Frame.curves_allow hd
  have hx := (sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
    (p₁:=d.firstPay) (by
      change d.firstPay*scale ≤ d.j*scale*((d.mass-d.gate)/d.mass)
      unfold Frame.firstPay
      exact le_of_eq (by ring)) (Frame.blend_first hd)
  obtain ⟨hₐ,hb,hc⟩ := Frame.reserve_allow hd
  have hy := sel.quick_bill s.survey hsg.le
    (fun _ hP ha _ ht hz => hP.others s.survey hwin u hh ht hz ha)
    hgd hμ hₐ hb hc (w:=d.secondPay) (by
      change d.secondPay ≤ d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
      unfold Frame.secondPay
      exact le_of_eq (by ring)) (Frame.blend_second hd)
  have hz := divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+loss)*scale at hz
  change _ ≤ (paid d+loss)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedInterval

section PackRevisedDuplex
set_option Elab.async false
-- Source module RevisedProject
section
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
variable {l₀ : Projection} {j₁ : Bin}
open MvPolynomial (pderiv)
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable (l₀)
variable {s r₁ : ℚ} {n : ℕ}
theorem surface_probe (q : Weigh N G C) (hp : P.IsPrime) (hi : independent l₀.e P)
    (hd : dim P = 2) (h : OneLight P) : Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)) := by
  letI := (l₀.prime hp hi).comap l₀.π
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi',hw⟩ : ∃ i, pderiv i f ∉ P ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  have hc := l₀.center hp hi
  refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
    (fun j _ => q.high j) (by rw [he,hc,hd];decide) (r:=1) (by rw [hc];exact l₀.dimension hp hi) rfl ?_
  · apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint,hc]
    · rwa [ker_geomPoint,hc]
  erw [exp_erase N.w (mem_univ i)]
  rw [he,hc,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem surface_depth {M₁ : Ideal (MvPolynomial (Fin 4) (Generic 1))}
    (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (ht : Later N C P 1 z s b r₁) (a : ℚ)
    (hm : M₁.IsPrime) (h : M₁ < l₀.image P) (hu : dim M₁ < 4) :
    childFloor a z s r₁ (dim M₁) ≤ height N l₀.π (unitC C) M₁ := by
  have hl := l₀.lift_strict hp hi h
  have hh := dim_strict (hm.comap l₀.π) hl hp.ne_top
  rw [hd,l₀.shift hm] at hh
  have h₀ : 2 ≤ dim M₁ := by omega
  interval_cases he : dim M₁
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
  exact ht.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
theorem edge_eq (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
    deg (l₀.image P) l₀.D = 88024 * edgeCost l₀.u P 1 := by
  have he := l₀.dimension hp hi
  rw [hd] at he
  have hj : dim (l₀.image P) = 1 := Nat.succ.inj he
  have hf := jet_good.mul (l₀.gv.pow l₀.m)
  have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
  rw [deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
  rw [mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
    mixed_plus (L:=[l₀.u]) (by simpa [ProperList] using l₀.gu) hd.le hf l₀.gu,
    hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
  unfold Projection.image
  ring
end Projected
def sideCost (l : Projection) (E : ℚ) (P : Ideal R) := edgeCost l.u P 1 / (4*l.β*Dual.V*E^2)
def sideRent (l : Projection) (E : ℚ) (P : Ideal R) := (median-beginAt)*sideCost l E P
structure Side (N : Net Ω (Fin 5)) (C : ℕ) (j₁ : Bin) (l : Projection) (P : Ideal R) : Prop where
  pick : Pick N C (gateTime j₁) P
  size : dim P = 2
  light : OneLight P
  free : independent l.e P
  edge : deg (l.image P) l.D = 88024 * edgeCost l.u P 1
theorem side_left (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 3)
    (hh : OneLight P) : Side N C j₁ firstProjection P := by
  have hi : independent firstProjection.e P := independent_slotsS h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 4)
    (hh : OneLight P) : Side N C j₁ secondProjection P := by
  have hi : independent secondProjection.e P := independent_slotsT h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable (q₀ : Side N C j₁ l₀ P)
include q₀
theorem cost_nn (he : 0 < E) : 0 ≤ sideCost l₀ E P := by
  have := l₀.β_pos
  have := Dual.V_pos
  exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn (he : 0 < E) : 0 ≤ sideRent l₀ E P :=
  mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
theorem price_eq (hs : ScaleEq G C E) :
    sideCost l₀ E P * (l₀.W:ℚ) / unitC C ^ (4-1) * (↑(C*G^2:ℕ):ℚ) =
      deg (l₀.image P) l₀.D := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have he := hs.large
  have hb := l₀.β_pos
  have hv := Dual.V_pos
  rw [q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  field_simp
theorem site (q : Weigh N G C) (hs : ScaleEq G C E) (a : ℚ) :
    Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
      (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)) := by
  have ht := q₀.pick.later (by rw [q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
  rw [rankKid,q₀.size,show 2-1=1 from rfl] at ht
  have hp := q₀.pick.prime
  exact ⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
    ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
    (l₀.height_eq hp q₀.free).le.trans ht.1,fun _ => Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedDuplex
section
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
variable {ls : List Bin} {limit : ℕ}
variable {i j : Bin} {k f : ℕ} {p₁ : Projection} {L : Layers (value M)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_control (s : Selection N G C E L f ls i j)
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

theorem side_receipt (s : Selection N G C E L f ls i j)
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

theorem side_total (s : Selection N G C E L f ls i j)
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

theorem Regular.joined (reg : Regular N C i j g w₀ Γ Δ cut) (s : Selection N G C E L f ls i j)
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
end
end PackRevisedDuplex
