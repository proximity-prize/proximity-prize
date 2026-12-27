import ProximityPrize.SubmissionLower.RevisedPartition
import ProximityPrize.SubmissionLower.RevisedCash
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
